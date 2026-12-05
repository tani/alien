function report(line, rule, actual, limit) {
    printf "%s:%d: %s (%d > %d)\n", FILENAME, line, rule, actual, limit
    failed = 1
}

function report_docstring(line) {
    printf "%s:%d: missing nonempty docstring\n", FILENAME, line
    failed = 1
}

# Track just the outer forms of a named definition. A list in the
# documentation position is provisionally a declaration until its head.
function read_definition_form(kind, token,    owner) {
    owner = declaration_owner[depth]
    if (owner) {
        if (kind != "token" || token != "declare")
            definition_phase[owner] = "forms"
        declaration_owner[depth] = 0
    }

    if (definition_phase[depth] == "name") {
        definition_phase[depth] = "arguments"
    } else if (definition_phase[depth] == "arguments") {
        # Defmethod qualifiers are tokens before its specialized lambda list.
        if (kind == "list" || (kind == "token" && token == "nil"))
            definition_phase[depth] = "documentation"
    } else if (definition_phase[depth] == "documentation") {
        if (saw_docstring[depth])
            follows_docstring[depth] = 1
        if (kind == "list")
            return depth
        if (kind == "string" && !saw_docstring[depth]) {
            saw_docstring[depth] = 1
            docstring_owner = depth
        } else {
            definition_phase[depth] = "forms"
        }
    }
    return 0
}

FNR == 1 {
    depth = lines = comment = 0
    head[0] = wants[0] = binding[0] = 0
    definition_phase[0] = ""
    declaration_owner[0] = docstring_owner = 0
    quoted = ""
}

{
    s = $0
    gsub(/\t/, "    ", s)

    if (length(s) > 120)
        report(FNR, "line width", length(s), 120)

    match(s, /^ */)
    if (RLENGTH > 16)
        report(FNR, "indentation", RLENGTH, 16)

    code = 0

    for (i = 1; i <= length(s);) {
        c = substr(s, i, 1)
        p = substr(s, i, 2)

        if (comment) {
            if (p == "#|") { comment++; i += 2 }
            else if (p == "|#") { comment--; i += 2 }
            else i++
            continue
        }

        if (quoted != "") {
            if (c !~ /[[:space:]]/) code = 1
            if (c == "\\") {
                if (docstring_owner && substr(s, i + 1, 1) ~ /[^[:space:]]/)
                    nonempty_docstring[docstring_owner] = 1
                i += 2
            } else if (c == quoted) {
                quoted = ""
                docstring_owner = 0
                i++
            } else {
                if (docstring_owner && c !~ /[[:space:]]/)
                    nonempty_docstring[docstring_owner] = 1
                i++
            }
            continue
        }

        if (p == "#|") { comment++; i += 2; continue }
        if (c == ";") break
        if (c ~ /[[:space:]]/) { i++; continue }

        code = 1

        if (c == "(") {
            owner = read_definition_form("list", "")
            head[depth] = 0
            depth++
            binding[depth] = wants[depth - 1]
            fn[depth] = binding[depth - 1]
            wants[depth - 1] = wants[depth] = 0
            head[depth] = 1
            start[depth] = FNR
            base[depth] = lines
            declaration_owner[depth] = owner
            definition_phase[depth] = ""
            saw_docstring[depth] = nonempty_docstring[depth] = 0
            follows_docstring[depth] = 0
            i++
        } else if (c == ")") {
            # An empty list is not a declaration.
            if (declaration_owner[depth])
                definition_phase[declaration_owner[depth]] = "forms"
            size = lines + 1 - base[depth]
            if (depth && fn[depth] && size > 20)
                report(start[depth], "definition length", size, 20)
            if (depth && definition_phase[depth] != "" &&
                (!nonempty_docstring[depth] || !follows_docstring[depth]))
                report_docstring(start[depth])
            if (depth) depth--
            i++
        } else if (p == "#\\") {
            read_definition_form("other", "")
            head[depth] = wants[depth] = 0
            if (match(substr(s, i + 2), /^[^[:space:]()";'`,|\\]+/))
                i += 2 + RLENGTH
            else i += 3
        } else if (c == "\"" || c == "|") {
            read_definition_form(c == "\"" ? "string" : "other", "")
            head[depth] = wants[depth] = 0
            quoted = c
            i++
        } else if (match(substr(s, i), /^([^[:space:]()";'`,|\\]|\\.)+/)) {
            token = tolower(substr(s, i, RLENGTH))
            sub(/^(cl|common-lisp)::?/, "", token)
            read_definition_form("token", token)
            i += RLENGTH
            wants[depth] = 0

            if (head[depth]) {
                if (token ~ /^(defun|defmethod|defmacro|lambda)$/)
                    fn[depth] = 1
                if (token ~ /^(defun|defmethod|defmacro)$/)
                    definition_phase[depth] = "name"
                if (token ~ /^(flet|labels|macrolet)$/)
                    wants[depth] = 1
            }

            head[depth] = 0
        } else {
            read_definition_form("other", "")
            head[depth] = wants[depth] = 0
            i++
        }
    }

    lines += code
}

END { exit (failed ? 1 : 0) }
