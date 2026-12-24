import MoT.SrfMeas
import MoT.Anc_3_text2

/-!
# 24.N14: the field near the tag

`√2 < γ < 2`, `b = γ/2`, `c = γ - 2/γ`, `d = Q - γ = 2/γ - b`, `λ = d/b`, `v = 1`, `e = e^1`. Fields live on the upper half plane; the strip point
`x + iθ` is `e^{x+iθ}`, so the upper edge of the strip is `(-∞,0)` and the lower edge `(0,∞)`. `h₀ = G - c|Re ·| + b K(·,1)` is `rooted γ c 1 0 p`
(word for word as in 24.N8), `p` = the Brownian motions of `G` and its lateral field. The coordinate `z` of the node is `w - e`, so the tag is `0`.
`x₀`, `yOut`: length of the upper edge, and of the lower edge outside `{|w - e| < 1}`. The data of 24.N12: `p` under the law biased by `x₀^{-λ}`,
`W` independent Gamma`(λ)`, `u = b⁻¹ log (W/x₀)`.

(a) and (c) are `n14`, with one `(D, B, Y)`: `D` the semicircle average, `√2 B` the radial motion inside `{|z| < 1}`, `Y` the lateral field about the tag.
(a) is stated before the bias; the bias is a function of `x₀`, so the independence holds after it.

(b) is not typed again: it is `MoT.Sec24N7b.n7_split` at `a = d`. `splitPath d (q, m')` is `τ ↦ √2 B_τ - d τ` given that its maximum is `m'`, the
argmax is `lastAt 2 d q.1 m'`, the maximum has density `d e^{-d m'}`, and before and after the argmax `m' - ·` is `q.1` reversed and `q.2`.
`toH`, `lastAt`, `splitPath`, `pi3` below are word for word those of 24.N7b.

(c) uses that kernel at `m' = b⁻¹ log R + m` for each fixed `m`. In the coordinate `z' = e^H z` the field minus `b⁻¹ log R` is `tagField`.
"Field tested on an annulus, area and length there" is typed as joint convergence in law of finitely many readings: pairings with test functions of the
half plane, integrals of the area against continuous compactly supported functions on `ℂ` away from `0` (so up to the edges), integrals of the length
against such functions on `ℝ`, and `D + u`. In the limit `D + u` is independent of the radial motion and of the lateral field: the limit is taken under
the product measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Sec24N14

/-! ## The data of 24.N8 and 24.N12 -/

/-- `b K(·, v)`, as in 24.N8. -/
def insert (γ v : ℝ) (z : ℂ) : ℝ :=
  γ / 2 * (-(2 * Real.log ‖z - (Real.exp v : ℂ)‖) + 2 * Real.log (max ‖z‖ 1) + 2 * v)

/-- `h_v` with the constant `u`, as in 24.N8. -/
def rooted (γ a v u : ℝ) (p : TwoSided × HField) : HField :=
  radField γ (fun x => twoBM 2 p.1 x - a * |x| + u) p.2 + regular hWin (insert γ v)

def b (γ : ℝ) : ℝ := γ / 2
def c (γ : ℝ) : ℝ := γ - 2 / γ
def d (γ : ℝ) : ℝ := 2 / γ - γ / 2
def lam (γ : ℝ) : ℝ := d γ / b γ

/-- `h₀`. -/
def h0 (γ : ℝ) (p : TwoSided × HField) : HField := rooted γ (c γ) 1 0 p

def x0 (γ : ℝ) (p : TwoSided × HField) : ℝ := (qLen γ (h0 γ p) (Iio 0)).toReal

def yOut (γ : ℝ) (p : TwoSided × HField) : ℝ≥0∞ := qLen γ (h0 γ p) {x : ℝ | 0 < x ∧ 1 ≤ |x - Real.exp 1|}

instance : Inhabited HField := ⟨0⟩

/-- The law of `G` biased by `x₀^{-λ}` and normalised. -/
def biased (γ : ℝ) : Measure (TwoSided × HField) :=
  prb ((fieldSample hWin latH).withDensity fun p => ENNReal.ofReal (x0 γ p ^ (-lam γ)))

/-- The biased data and the independent `W`. -/
def tagged (γ : ℝ) : Measure ((TwoSided × HField) × ℝ) := (biased γ).prod (gammaMeasure (lam γ) 1)

/-- `u = b⁻¹ log (W / x₀)`. -/
def uOf (γ : ℝ) (a : (TwoSided × HField) × ℝ) : ℝ := (b γ)⁻¹ * Real.log (a.2 / x0 γ a.1)

/-- `h₀` in the coordinate `z = w - e`. -/
def atTag (γ : ℝ) (p : TwoSided × HField) : HField := chg γ hWin (fun z => z + (Real.exp 1 : ℂ)) (h0 γ p)

/-- `{|z| < 1}` in the upper half plane. -/
def halfDisk : Window := ⟨{z : ℂ | 0 < z.im ∧ ‖z‖ < 1},
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- `ε₁(z) = -b log |1 + z/e|`. -/
def eps (γ : ℝ) (z : ℂ) : ℝ := -(b γ) * Real.log ‖1 + z / (Real.exp 1 : ℂ)‖

/-! ## The kernel of (b), as in 24.N7b -/

def toH (f : ℝ≥0 → ℝ) : HalfPath := if h : Continuous f then ⟨f, h⟩ else 0

def lastAt (v e : ℝ) (β : Fin 3 → HalfPath) (m : ℝ) : ℝ≥0 := sSup {s | condPos v e β s = m}

def splitPath (a : ℝ) (q : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) : HalfPath :=
  toH fun t => if t ≤ lastAt 2 a q.1.1 q.2 then q.2 - condPos 2 a q.1.1 (lastAt 2 a q.1.1 q.2 - t)
    else q.2 - condPos 2 a q.1.2 (t - lastAt 2 a q.1.1 q.2)

def pi3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ => wiener

/-! ## (c) -/

/-- The sample before the limit: the tagged data and the two copies of `R^{2,d}`. -/
abbrev Pre : Type := ((TwoSided × HField) × ℝ) × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))

def preLaw (γ : ℝ) : Measure Pre := (tagged γ).prod (pi3.prod pi3)

/-- The maximum `M = b⁻¹ log R + m`. -/
def maxAt (γ R m : ℝ) : ℝ := (b γ)⁻¹ * Real.log R + m

/-- The argmax `H` given `M`. -/
def argAt (γ R m : ℝ) (ω : Pre) : ℝ := lastAt 2 (d γ) ω.2.1 (maxAt γ R m)

/-- The field minus `b⁻¹ log R` in the coordinate `z' = e^H z`, given the maximum `M`: `D + u + m + (P(H - log|z'|) - M) - Q log|z'|`, the
lateral field and `ε₁` at `e^{-H} z'`, where `P = splitPath d (·, M)`. -/
def tagField (γ R m : ℝ) (D : TwoSided × HField → ℝ) (Y : TwoSided × HField → HField) (ω : Pre) : HField :=
  pullAdd hWin (fun z => (Real.exp (-argAt γ R m ω) : ℂ) * z) (fun _ => 0) (Y ω.1.1) +
    regular hWin fun z => D ω.1.1 + uOf γ ω.1 + m
      + splitPath (d γ) (ω.2, maxAt γ R m) (argAt γ R m ω - Real.log ‖z‖).toNNReal - maxAt γ R m
      - Q γ * Real.log ‖z‖ + eps γ ((Real.exp (-argAt γ R m ω) : ℂ) * z)

/-- The finitely many readings of a field, with the value `s` of `D + u`. -/
def readings (γ : ℝ) {n k l : ℕ} (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ) (h : HField) (s : ℝ) :
    (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ :=
  (fun i => h (φ i), fun i => ∫ z, f i z ∂qArea γ h, fun i => ∫ x, g i x ∂qLen γ h, s)

/-- The law of `D + u`. -/
def lawDu (γ : ℝ) (D : TwoSided × HField → ℝ) : Measure ℝ := (tagged γ).map fun a => D a.1 + uOf γ a

theorem n14 (γ : ℝ) (hγ : γ ∈ Ioo √2 2) :
    ∃ (D : TwoSided × HField → ℝ) (B : TwoSided × HField → HalfPath) (Y : TwoSided × HField → HField),
      Measurable D ∧ Measurable B ∧ Measurable Y ∧
      -- (a)
      (∀ᵐ p ∂fieldSample hWin latH, restrictField halfDisk (atTag γ p) = restrictField halfDisk (Y p) +
          regular halfDisk fun z => D p + √2 * B p (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z) ∧
      (fieldSample hWin latH).map B = wiener ∧
      (fieldSample hWin latH).map Y = gaussField hWin latH ∧
      AEMeasurable (x0 γ) (fieldSample hWin latH) ∧ AEMeasurable (yOut γ) (fieldSample hWin latH) ∧
      IndepFun B (fun p => (D p, x0 γ p, yOut γ p, Y p)) (fieldSample hWin latH) ∧
      (∀ t : ℝ, Integrable (fun p => Real.exp (t * D p)) (fieldSample hWin latH)) ∧
      -- (c)
      ∀ (m : ℝ) (n k l : ℕ) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ),
        (∀ i, Continuous (f i) ∧ HasCompactSupport (f i) ∧ (0 : ℂ) ∉ tsupport (f i)) →
        (∀ i, Continuous (g i) ∧ HasCompactSupport (g i) ∧ (0 : ℝ) ∉ tsupport (g i)) →
        (∀ R : ℝ, AEMeasurable (fun ω => readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) (preLaw γ)) ∧
        AEMeasurable (fun q : ℝ × (TwoSided × HField) => readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1)
          ((lawDu γ D).prod (fieldSample hWin latH)) ∧
        ∀ F : ((Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ) →ᵇ ℝ,
          Tendsto (fun R : ℝ => ∫ ω, F (readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) ∂preLaw γ) atTop
            (𝓝 (∫ q, F (readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) ∂(lawDu γ D).prod (fieldSample hWin latH)))  := by
  sorry

end MoT.Sec24N14
