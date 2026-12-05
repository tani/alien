function report(line, rule, actual, limit) {
    printf "%s:%d: %s (%d > %d)\n", FILENAME, line, rule, actual, limit
    failed = 1
}

FNR == 1 {
    depth = lines = comment = 0
    head[0] = wants[0] = binding[0] = 0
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
            if (c == "\\") i += 2
            else { if (c == quoted) quoted = ""; i++ }
            continue
        }

        if (p == "#|") { comment++; i += 2; continue }
        if (c == ";") break
        if (c ~ /[[:space:]]/) { i++; continue }

        code = 1

        if (c == "(") {
            head[depth] = 0
            depth++
            binding[depth] = wants[depth - 1]
            fn[depth] = binding[depth - 1]
            wants[depth - 1] = wants[depth] = 0
            head[depth] = 1
            start[depth] = FNR
            base[depth] = lines
            i++
        } else if (c == ")") {
            size = lines + 1 - base[depth]
            if (depth && fn[depth] && size > 20)
                report(start[depth], "definition length", size, 20)
            if (depth) depth--
            i++
        } else if (p == "#\\") {
            head[depth] = wants[depth] = 0
            if (match(substr(s, i + 2), /^[^[:space:]()";'`,|\\]+/))
                i += 2 + RLENGTH
            else i += 3
        } else if (c == "\"" || c == "|") {
            head[depth] = wants[depth] = 0
            quoted = c
            i++
        } else if (match(substr(s, i), /^([^[:space:]()";'`,|\\]|\\.)+/)) {
            token = tolower(substr(s, i, RLENGTH))
            i += RLENGTH
            wants[depth] = 0

            if (head[depth]) {
                sub(/^(cl|common-lisp)::?/, "", token)
                if (token ~ /^(defun|defmethod|defmacro|lambda)$/)
                    fn[depth] = 1
                if (token ~ /^(flet|labels|macrolet)$/)
                    wants[depth] = 1
            }

            head[depth] = 0
        } else {
            head[depth] = wants[depth] = 0
            i++
        }
    }

    lines += code
}

END { exit (failed ? 1 : 0) }
