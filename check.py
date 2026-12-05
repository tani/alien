"""Check the Common Lisp style rules and apply Parinfer indentation."""

import argparse
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path


NAMED_DEFINITIONS = {"defun", "defmethod", "defmacro"}
LOCAL_BINDINGS = {"flet", "labels", "macrolet"}
MAX_DEFINITION_LINES = 20
MAX_INDENT = 16
MAX_LINE_WIDTH = 120
INDENT = re.compile(r"[ \t]*")
PACKAGE_PREFIX = re.compile(r"^(?:cl|common-lisp)::?")
BLOCK_DELIMITER = re.compile(r"#\||\|#")
TOKEN = re.compile(
    r'(?P<space>\s+)|(?P<line_comment>;[^\n]*)|(?P<block_comment>#\|)'
    r'|(?P<character>\#\\(?:[^\s()";\'\x60,|\\]+|[\s\S]))'
    r'|(?P<string>"(?:[^"\\]|\\[\s\S])*")|(?P<open>\()|(?P<close>\))'
    r"""|(?P<atom>(?:[^\s()";'`,|\\]|\\[\s\S]|\|(?:[^|\\]|\\[\s\S])*\|)+)"""
    r"|(?P<reader>[',`])"
)


class SourceError(ValueError):
    def __init__(self, line, message):
        super().__init__(message)
        self.line = line


@dataclass
class Token:
    kind: str
    text: str
    offset: int
    start: int
    end: int

    @property
    def name(self):
        return PACKAGE_PREFIX.sub("", self.text.lower()) if self.kind == "atom" else None


@dataclass
class Form:
    start: int
    end: int = 0
    items: list = field(default_factory=list)

    @property
    def head(self):
        if self.items and isinstance(self.items[0], Token):
            return self.items[0].name
        return None


def block_end(source, offset, line):
    depth = 1
    for delimiter in BLOCK_DELIMITER.finditer(source, offset):
        depth += 1 if delimiter[0] == "#|" else -1
        if depth == 0:
            return delimiter.end()
    raise SourceError(line, "unclosed block comment")


def tokenize(source):
    offset = 0
    line = 1
    while offset < len(source):
        match = TOKEN.match(source, offset)
        if match is None:
            raise SourceError(line, "unclosed string or escaped symbol")
        kind = match.lastgroup
        end = match.end()
        if kind == "block_comment":
            end = block_end(source, end, line)
        value = source[offset:end]
        last_line = line + value.count("\n")
        if kind != "space":
            yield Token(kind, value, offset, line, last_line)
        offset = end
        line = last_line


def indentation_input(source, tokens):
    """Shield Common Lisp syntax that Parinfer reads as structural punctuation."""
    parts = []
    offset = 0
    for token in tokens:
        value = token.text
        if token.kind == "line_comment":
            masked = ";" + " " * (len(value) - 1)
        elif token.kind == "block_comment":
            masked = re.sub(r"[^\r\n]", " ", value)
        elif token.kind in {"atom", "character"}:
            masked = re.sub(r"[^\r\n]", "x", value)
            if token.start != token.end:
                masked = '"' + masked[1:-1] + '"'
        else:
            continue
        parts.extend((source[offset:token.offset], masked))
        offset = token.offset + len(value)
    parts.append(source[offset:])
    return "".join(parts)


def indent_width(line):
    return len(INDENT.match(line)[0].replace("\t", "    "))


def line_width(line):
    return len(line.removesuffix("\r").replace("\t", "    "))


def autoindent(source, tokens, paren_mode):
    """Project Parinfer's indentation changes onto the original source lines."""
    shadow = indentation_input(source, tokens)
    protected = {line for token in tokens for line in range(token.start + 1, token.end + 1)}
    original_lines = source.split("\n")
    shadow_lines = shadow.split("\n")
    for number, line in enumerate(shadow_lines, 1):
        if number not in protected:
            prefix = INDENT.match(line)[0]
            shadow_lines[number - 1] = prefix.replace("\t", "    ") + line[len(prefix):]
    result = paren_mode("\n".join(shadow_lines), {})
    if not result["success"]:
        error = result["error"]
        raise SourceError(error["lineNo"] + 1, f"Parinfer {error['name']}")

    formatted_lines = result["text"].split("\n")
    lines = zip(original_lines, shadow_lines, formatted_lines, strict=True)
    for index, (original, masked, formatted) in enumerate(lines):
        if index + 1 in protected or not masked.strip() or masked.lstrip().startswith(")"):
            continue
        content = original.lstrip(" \t")
        delta = indent_width(formatted) - indent_width(masked)
        limit = min(MAX_INDENT, MAX_LINE_WIDTH - line_width(content))
        width = max(0, min(indent_width(original) + delta, limit))
        original_lines[index] = " " * width + content
    return "\n".join(original_lines)


def parse_forms(tokens, lines):
    root = Form(1)
    stack = [root]
    code_lines = [False] * (len(lines) + 1)
    for token in tokens:
        if token.kind in {"line_comment", "block_comment"}:
            continue
        for line in range(token.start, token.end + 1):
            code_lines[line] |= bool(lines[line - 1].strip())
        if token.kind == "open":
            form = Form(token.start)
            stack[-1].items.append(form)
            stack.append(form)
        elif token.kind == "close":
            if len(stack) == 1:
                raise SourceError(token.start, "unmatched closing parenthesis")
            stack.pop().end = token.end
        else:
            stack[-1].items.append(token)
    if len(stack) != 1:
        raise SourceError(stack[-1].start, "unclosed parenthesis")
    return root.items, code_lines


def has_docstring(form):
    for index, item in enumerate(form.items[2:], 2):
        if isinstance(item, Form) or item.name == "nil":
            body = form.items[index + 1:]
            break
    else:
        return False

    for index, item in enumerate(body):
        if isinstance(item, Form) and item.head == "declare":
            continue
        return (
            isinstance(item, Token)
            and item.kind == "string"
            and bool(re.sub(r"\\([\s\S])", r"\1", item.text[1:-1]).strip())
            and index + 1 < len(body)
        )
    return False


def definition_issues(forms, code_lines):
    pending = [(form, False, False) for form in reversed(forms) if isinstance(form, Form)]
    while pending:
        form, local_definition, binding_list = pending.pop()
        head = form.head
        if local_definition or head in NAMED_DEFINITIONS or head == "lambda":
            count = sum(code_lines[form.start:form.end + 1])
            if count > MAX_DEFINITION_LINES:
                yield form.start, f"definition length ({count} > {MAX_DEFINITION_LINES})"
        if head in NAMED_DEFINITIONS and not has_docstring(form):
            yield form.start, "missing nonempty docstring"
        pending.extend(
            (child, binding_list, head in LOCAL_BINDINGS and index == 1)
            for index, child in reversed(list(enumerate(form.items)))
            if isinstance(child, Form)
        )


def style_issues(source):
    lines = source.split("\n")
    forms, code_lines = parse_forms(tokenize(source), lines)
    for number, line in enumerate(lines, 1):
        width = line_width(line)
        if width > MAX_LINE_WIDTH:
            yield number, f"line width ({width} > {MAX_LINE_WIDTH})"
        indent = indent_width(line)
        if indent > MAX_INDENT:
            yield number, f"indentation ({indent} > {MAX_INDENT})"
    yield from definition_issues(forms, code_lines)


def check_file(path, fix, paren_mode):
    try:
        source = path.read_bytes().decode("utf-8")
        tokens = list(tokenize(source))
        formatted = autoindent(source, tokens, paren_mode)
        issues = list(style_issues(formatted))
        if fix and formatted != source:
            path.write_bytes(formatted.encode("utf-8"))
        elif formatted != source:
            issues.extend(
                (number, "indentation differs from Parinfer (run with --fix)")
                for number, (old, new) in enumerate(zip(source.split("\n"), formatted.split("\n"), strict=True), 1)
                if old != new
            )
    except SourceError as error:
        issues = [(error.line, str(error))]
    except (OSError, UnicodeError) as error:
        print(f"{path}: {error}", file=sys.stderr)
        return False
    for line, message in sorted(issues, key=lambda issue: issue[0]):
        print(f"{path}:{line}: {message}")
    return not issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fix", action="store_true", help="write corrected indentation before reporting style issues")
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    try:
        from parinfer import paren_mode
    except ImportError:
        parser.error("install Parinfer into this Python environment with python -m pip install -r requirements.txt")
    results = [check_file(path, args.fix, paren_mode) for path in args.files]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
