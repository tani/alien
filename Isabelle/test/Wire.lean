prelude

axiom statement : Prop
axiom evidence : statement

theorem copied : statement := evidence
theorem proofIdentity (p : Prop) (h : p) : p := h
