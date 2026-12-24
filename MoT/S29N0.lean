import MoT.S29N0G
import MoT.S29N0C

/-!
# Piece 29.N0 (, table row 29.N0): the chord in capacity time

Text: `43-sweep.tex` lines 20 to 27 and 358 to 385, `45-stationary.tex` lines 27 to 37. The plan has only words for this piece (2.5,
4.1); the statements below are written for its users 29.N1, 29.N3, 31.B3, 31.B4, 31.B5, 34.Z1, 34.Z1', 35.Z2, 35.Z2'.

Everything except `measurable_cut` is deterministic: it holds for *every* chord with a capacity time (`Zip.Drives a c`), for all times at
once. Almost every `SLE_K`, `K > 4`, is such a chord (`Zip.ae_drives`).

* `hulls`: hulls grow strictly, `D_t` is the unbounded component, the chord afterwards.
* `chart`: `g_t : ℍ → D_t` is conformal and onto, with continuous boundary values.
* `far`: beyond the outermost hit `f_t` is a homeomorphism of the real rays, inverse to the boundary values of `g_t`.
* `continuation`: the continuation is again a chord in capacity time, `g_t` carries it to the chord after `t`, and the later components.
* `closing`: the times of disconnection.
* `cut_cut`: two cuts one after the other are one cut.
* `measurable_cut`: capacity time, cut field and continuation are Borel, jointly in the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

/-- **Hulls.**
1. The remaining domain shrinks strictly.
2. `D_t` is open, is a component of `ℍ ∖ η[0,t]`, is unbounded, and every other component is bounded.
3. In every interval of times after `s` the chord visits `D_s` (so it is not constant on an interval, and not real on an interval).
4. After `s` the chord stays in the closure of `D_s`; in `ℍ` it is in `D_s` or at a point visited before `s`. -/
theorem hulls (h : Zip.Drives a c) :
    (∀ s t, s < t → rest a t ⊂ rest a s) ∧
    (∀ t, IsOpen (rest a t) ∧ IsComp (IGBlueprint.H \ a.track t) (rest a t) ∧ ¬ Bornology.IsBounded (rest a t) ∧
      ∀ U, IsComp (IGBlueprint.H \ a.track t) U → U ≠ rest a t → Bornology.IsBounded U) ∧
    (∀ s t, s < t → ∃ v ∈ Ioo s t, a.η v ∈ rest a s) ∧
    ∀ s t, s ≤ t → a.η t ∈ closure (rest a s) ∧ (a.η t ∈ IGBlueprint.H → a.η t ∈ rest a s ∨ a.η t ∈ a.track s) :=
  hulls_all h

/-- **The centered chart `g_t`.**
1. It maps `ℍ` conformally onto `D_t`, and moves points by a bounded distance.
2. It has a limit at each point of the real line; with these values it is continuous on the closed half-plane, which is mapped onto the
   closure of `D_t`.
3. The origin goes to the tip; a real point never goes into `D_t`: it goes to the chord before `t` or to the real line.
4. `f_t` is the inverse. -/
theorem chart (h : Zip.Drives a c) (t : ℝ≥0) :
    (Conf (a.unzip t) hWin hWin ∧ BijOn (a.unzip t) IGBlueprint.H (rest a t) ∧
      ∃ C : ℝ, ∀ z ∈ IGBlueprint.H, ‖a.unzip t z - z‖ ≤ C) ∧
    (EqOn (gBar a t) (a.unzip t) IGBlueprint.H ∧ ContinuousOn (gBar a t) {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → Tendsto (a.unzip t) (𝓝[IGBlueprint.H] z) (𝓝 (gBar a t z))) ∧
      gBar a t '' {z | 0 ≤ z.im} = closure (rest a t)) ∧
    (gBar a t 0 = a.η t ∧ ∀ x : ℝ, gBar a t x ∉ rest a t ∧ (gBar a t x ∈ a.track t ∨ (gBar a t x).im = 0)) ∧
    (∀ z ∈ IGBlueprint.H, a.centered t (a.unzip t z) = z) ∧ ∀ z ∈ rest a t, a.unzip t (a.centered t z) = z :=
  chart_all h t

/-- **The continuation.**
1. `tail a t` is the continuation `a.liftedFuture t` in capacity time.
2. `g_t (η_t(u)) = η(t+u)` for all `u`, by the boundary values.
3. The remaining domain at time `t+u` is the image of the remaining domain of the continuation.
4. "`g_s(η_s[0,v] ∩ ℍ) = η[s,s+v] ∩ D_s`", and the same for the whole chord.
5. The components of the complement of the chord which lie in `D_t` are the images of the components for the continuation, at every later
   time and for the whole chord. -/
theorem continuation (h : Zip.Drives a c) (t : ℝ≥0) :
    Zip.Drives (tail a t) (a.liftedFuture t) ∧
    (∀ u, gBar a t ((tail a t).η u) = a.η (t + u)) ∧
    (∀ u, a.unzip t '' rest (tail a t) u = rest a (t + u)) ∧
    (∀ u, a.unzip t '' ((tail a t).track u ∩ IGBlueprint.H) = a.η '' Icc t (t + u) ∩ rest a t) ∧
    (a.unzip t '' (range (tail a t).η ∩ IGBlueprint.H) = range a.η ∩ rest a t) ∧
    (∀ u, ∀ U ⊆ IGBlueprint.H, IsComp (IGBlueprint.H \ (tail a t).track u) U ↔
      IsComp (IGBlueprint.H \ a.track (t + u)) (a.unzip t '' U)) ∧
    ∀ U ⊆ IGBlueprint.H, IsComp (IGBlueprint.H \ range (tail a t).η) U ↔
      IsComp (IGBlueprint.H \ range a.η) (a.unzip t '' U) :=
  ⟨drives_tail h t, gBar_tail h t, rest_add h t, image_track h t, image_range h t, fun u _ hU => comp_track h t u hU,
    fun _ hU => comp_range h t hU⟩

/-- **Disconnection.** Let `V` be a component of the complement of the whole chord.
1. At each time `t`, either `V` lies in `D_t`, or `V` is already a component of `ℍ ∖ η[0,t]` and does not meet `D_t`; not both.
2. If `V` is disconnected at some time, it lies in `D_t` exactly for the times `t` before `closeCap a V`.
3. If it lies in `D_t`, it is the image of a component `U` for the continuation, which is disconnected `t` earlier. -/
theorem closing (h : Zip.Drives a c) {V : Set ℂ} (hV : IsComp (IGBlueprint.H \ range a.η) V) :
    (∀ t, (V ⊆ rest a t ∨ IsComp (IGBlueprint.H \ a.track t) V ∧ Disjoint V (rest a t)) ∧
      ¬ (V ⊆ rest a t ∧ IsComp (IGBlueprint.H \ a.track t) V)) ∧
    ((∃ t, IsComp (IGBlueprint.H \ a.track t) V) → ∀ t, V ⊆ rest a t ↔ t < Zip.closeCap a V) ∧
    ∀ t, V ⊆ rest a t → ∃ U ⊆ IGBlueprint.H, IsComp (IGBlueprint.H \ range (tail a t).η) U ∧ a.unzip t '' U = V ∧
      ((∃ s, IsComp (IGBlueprint.H \ a.track s) V) →
        (∃ s, IsComp (IGBlueprint.H \ (tail a t).track s) U) ∧ Zip.closeCap a V = t + Zip.closeCap (tail a t) U) :=
  closing_all h hV

/-- **Two cuts one after the other.** The chord after the cut at `t` has a capacity time, which is that of `tail a t`; and the cut at `u`
of the cut at `t` is the cut at `t + u`. -/
theorem cut_cut (γ : ℝ) {x : HField × Curve} (hx : x.2 ∈ Chords) (t u : ℝ≥0) :
    (Zip.cutAt γ x t).2 ∈ Chords ∧
    ((Zip.capOf (Zip.cutAt γ x t).2).η = (tail (Zip.capOf x.2) t).η ∧ (Zip.capOf (Zip.cutAt γ x t).2).W = (tail (Zip.capOf x.2) t).W) ∧
    Zip.cutAt γ (Zip.cutAt γ x t) u = Zip.cutAt γ x (t + u) :=
  cut_cut_all γ hx t u

/-- **Measurability.** The chords with a capacity time are a Borel set. On it trace, driver, chart and the cut `(g_t^* h, η_t)` are
Borel functions of the time and the pair *together*. So the cut of a random pair at a random time is almost everywhere measurable, also
if the time is chosen from field and chord. -/
theorem measurable_cut (γ : ℝ) :
    MeasurableSet Chords ∧
    (Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).η p.2) ∧ (Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).W p.2) ∧
    (∀ z ∈ IGBlueprint.H, Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).unzip p.2 z) ∧
    (Measurable fun p : (HField × Chords) × ℝ≥0 => Zip.cutAt γ (p.1.1, (p.1.2 : Curve)) p.2) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → HField × Curve) (T : Ω → ℝ≥0),
      AEMeasurable X P → AEMeasurable T P → (∀ᵐ ω ∂P, (X ω).2 ∈ Chords) → AEMeasurable (fun ω => Zip.cutAt γ (X ω) (T ω)) P :=
  ⟨measurableSet_chords, meas_eta, meas_W, fun _ hz => meas_unzip hz, meas_cut γ, fun _ _ _ _ _ hX hT hc => aemeas_cut γ hX hT hc⟩

end MoT.S29N0
