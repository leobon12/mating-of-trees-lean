import MoT.Num.N23_C4CaseB2

/-! # Case B, the error

The curve meets `B(z,e)`, but only after the radius of `w` has fallen to `c₁/8`. Before that time and after the first approach to
`z` there is a time at which the sine of one of the points is at most `C (c/|z-w|)^{1/8}`. From there: `w` has a small sine and the
curve must come closer to `w`; or `z` has a small sine and its distance falls by the factor `1 - x` or more; or the distance of `z`
was already within the factor `1 - x` of `e`, which by the one-point estimate with a rate has a probability of order `x e^λ`. The
statement `caseB_error` and its proof are in the imported file. -/
