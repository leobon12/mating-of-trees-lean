import MoT.S35TPDef
import MoT.S35S4BB

/-!
# Lemma 35.1, last sentence, part A: two spaces which obey the rules with the same marked path are homeomorphic

The proof is that of the text and of `S35S4B`, for arbitrary spaces. `Img x y`: the points `x`, `y` of the two spaces have the same name.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35TP

open For S35S4B

variable {γ : ℝ} {e : Side} {s : Zip.SideCode γ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {Q : ℝ → Y} {Q' : ℝ → Y'}
  {φ : Zip.falls s.path → Sph → Y} {φ' : Zip.falls s.path → Sph → Y'} {g g' : Zip.falls s.path → HField} {a b : Zip.falls s.path → ℝ}

theorem affSph_inv {a : ℝ} (b : ℝ) (ha : 0 < a) (w : Sph) :
    atInfinity (affChart a b) (atInfinity (affChart a⁻¹ (-(b / a))) w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (aff_inv b ha z)

theorem affSph_inv' {a : ℝ} (b : ℝ) (ha : 0 < a) (w : Sph) :
    atInfinity (affChart a⁻¹ (-(b / a))) (atInfinity (affChart a b) w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (aff_inv' b ha z)

theorem affSph_half {a : ℝ} (b : ℝ) (ha : 0 < a) {w : Sph} (hw : w ∈ half) : atInfinity (affChart a b) w ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨_, aff_mem ha hz, rfl⟩

theorem affSph_real (a b x : ℝ) : atInfinity (affChart a b) (realPt x) = realPt (a * x + b) := congrArg pt (aff_real a b x)

/-- The charts of the disks differ by `z ↦ a z + b`, and corresponding boundary points have the same time on the contour. -/
structure Rel (Q : ℝ → Y) (Q' : ℝ → Y') (φ : Zip.falls s.path → Sph → Y) (φ' : Zip.falls s.path → Sph → Y') (a b : Zip.falls s.path → ℝ) :
    Prop where
  pos : ∀ r, 0 < a r
  real : ∀ r x, ∃ t, φ' r (realPt x) = Q' t ∧ φ r (atInfinity (affChart (a r) (b r)) (realPt x)) = Q t

omit [TopologicalSpace Y] [TopologicalSpace Y'] in
theorem Rel.symm (R : Rel Q Q' φ φ' a b) : Rel Q' Q φ' φ (fun r => (a r)⁻¹) (fun r => -(b r / a r)) := by
  refine ⟨fun r => inv_pos.2 (R.pos r), fun r x => ?_⟩
  obtain ⟨t, h1, h2⟩ := R.real r ((a r)⁻¹ * x + -(b r / a r))
  rw [← affSph_real] at h1 h2
  rw [affSph_inv _ (R.pos r)] at h2
  exact ⟨t, h2, h1⟩

/-- `x` and `y` have the same name. -/
def Img (Q : ℝ → Y) (Q' : ℝ → Y') (φ : Zip.falls s.path → Sph → Y) (φ' : Zip.falls s.path → Sph → Y') (a b : Zip.falls s.path → ℝ)
    (x : Y') (y : Y) : Prop :=
  (∃ t, x = Q' t ∧ y = Q t) ∨ ∃ r, ∃ w ∈ half, x = φ' r w ∧ y = φ r (atInfinity (affChart (a r) (b r)) w)

omit [TopologicalSpace Y] [TopologicalSpace Y'] in
theorem Img.symm (R : Rel Q Q' φ φ' a b) {x : Y'} {y : Y} (h : Img Q Q' φ φ' a b x y) :
    Img Q' Q φ' φ (fun r => (a r)⁻¹) (fun r => -(b r / a r)) y x := by
  rcases h with ⟨t, h1, h2⟩ | ⟨r, w, hw, h1, h2⟩
  · exact .inl ⟨t, h2, h1⟩
  · exact .inr ⟨r, _, affSph_half _ (R.pos r) hw, h2, by rw [affSph_inv' _ (R.pos r)]; exact h1⟩

variable (A : Obeys e s Q φ g) (B : Obeys e s Q' φ' g') (R : Rel Q Q' φ φ' a b)

include A B in
theorem fibre_iff (t t' : ℝ) : Q' t = Q' t' ↔ Q t = Q t' := by
  rcases lt_trichotomy t t' with h | rfl | h
  · rw [A.slidetime _ _ h, B.slidetime _ _ h]
  · simp
  · rw [eq_comm, eq_comm (a := Q t), A.slidetime _ _ h, B.slidetime _ _ h]

include A B in
theorem Img.unique {x : Y'} {y y' : Y} (h : Img Q Q' φ φ' a b x y) (h' : Img Q Q' φ φ' a b x y') : y = y' := by
  have off : ∀ {t r w}, w ∈ half → Q' t ≠ φ' r w := fun {t r w} hw h =>
    disjoint_left.1 (B.disk_off r) ⟨w, hw, rfl⟩ ⟨t, h⟩
  rcases h with ⟨t, h1, h2⟩ | ⟨r, w, hw, h1, h2⟩ <;> rcases h' with ⟨t', k1, k2⟩ | ⟨r', v, hv, k1, k2⟩
  · rw [h2, k2]; exact (fibre_iff A B t t').1 (h1.symm.trans k1)
  · exact (off hv (h1.symm.trans k1)).elim
  · exact (off hw (k1.symm.trans h1)).elim
  · obtain rfl : r = r' := by
      by_contra hr
      exact disjoint_left.1 (B.disk_disj _ _ hr) ⟨w, hw, h1.symm⟩ ⟨v, hv, k1.symm⟩
    rw [h2, k2, B.disk_inj r hw hv (h1.symm.trans k1)]

omit [TopologicalSpace Y] in
include B in
theorem Img.total (x : Y') : ∃ y, Img Q Q' φ φ' a b x y := by
  rcases B.cover x with ⟨t, rfl⟩ | ⟨r, w, hw, rfl⟩
  · exact ⟨Q t, .inl ⟨t, rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨r, w, hw, rfl, rfl⟩⟩

include A B R in
/-- The correspondence on the closed disks, with boundary and root. -/
theorem img_closed (r : Zip.falls s.path) {w : Sph} (hw : w ∈ closure half) :
    Img Q Q' φ φ' a b (φ' r w) (φ r (atInfinity (affChart (a r) (b r)) w)) := by
  rcases closed_cases hw with ⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | rfl
  · exact .inr ⟨r, _, ⟨z, hz, rfl⟩, rfl, rfl⟩
  · exact .inl (R.real r x)
  · exact .inl ⟨r, B.root r, A.root r⟩

include A B in
/-- On the contour, by properness: if `Q' (t n) → x`, a subsequence of the times converges. -/
theorem contour_seq {t : ℕ → ℝ} {x : Y'} {y : Y} (hx : Tendsto (fun n => Q' (t n)) atTop (𝓝 x)) (h : Img Q Q' φ φ' a b x y) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => Q (t (σ n))) atTop (𝓝 y) := by
  have := B.metr
  obtain ⟨t₀, -, σ, hσ, hl⟩ := (B.proper _ hx.isCompact_insert_range).tendsto_subseq (x := t) fun n => .inr ⟨n, rfl⟩
  have h1 : x = Q' t₀ := tendsto_nhds_unique (hx.comp hσ.tendsto_atTop) ((B.cont.tendsto t₀).comp hl)
  have h2 : y = Q t₀ := h.unique A B (.inl ⟨t₀, h1, rfl⟩)
  exact ⟨σ, hσ, h2 ▸ (A.cont.tendsto t₀).comp hl⟩

include A B R in
/-- **The sequential test** of the text. -/
theorem img_seq {x : ℕ → Y'} {y : ℕ → Y} {x₀ : Y'} {y₀ : Y} (h : ∀ n, Img Q Q' φ φ' a b (x n) (y n)) (h₀ : Img Q Q' φ φ' a b x₀ y₀)
    (hx : Tendsto x atTop (𝓝 x₀)) : ∃ σ : ℕ → ℕ, Tendsto (fun n => y (σ n)) atTop (𝓝 y₀) := by
  have := B.metr
  by_cases hf : ∃ᶠ n in atTop, ∃ t, x n = Q' t ∧ y n = Q t
  · -- infinitely many points on the contour
    obtain ⟨σ, hσ, ht⟩ := extraction_of_frequently_atTop hf
    choose t h1 h2 using ht
    obtain ⟨τ, -, hl⟩ := contour_seq A B ((hx.comp hσ.tendsto_atTop).congr h1) h₀
    exact ⟨σ ∘ τ, hl.congr fun n => (h2 (τ n)).symm⟩
  · -- else infinitely many in open disks
    have hf' : ∃ᶠ n in atTop, ∃ r, ∃ w ∈ half, x n = φ' r w ∧ y n = φ r (atInfinity (affChart (a r) (b r)) w) :=
      ((not_frequently.1 hf).mono fun n hn => (h n).resolve_left hn).frequently
    obtain ⟨σ, hσ, ht⟩ := extraction_of_frequently_atTop hf'
    choose r w hw h1 h2 using ht
    have hxσ := hx.comp hσ.tendsto_atTop
    have hc : ∀ n, w n ∈ closure half := fun n => subset_closure (hw n)
    obtain ⟨τ, hτ | hτ⟩ := exists_increasing_or_nonincreasing_subseq (· = ·) r
    · -- all in one disk
      have hr : ∀ n, r (τ n) = r (τ 0) := fun n => by
        rcases n.eq_zero_or_pos with rfl | hn
        · rfl
        · exact (hτ 0 n hn).symm
      have := Lib.CurveBorel.sph_secondCountable
      obtain ⟨v, hv, ρ, hρ, hl⟩ := isClosed_closure.isCompact.tendsto_subseq fun n => hc (τ n)
      have hl' : Tendsto (fun n => w (τ (ρ n))) atTop (𝓝[closure half] v) := tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun n => hc _⟩
      have hx1 : Tendsto (fun n => φ' (r (τ 0)) (w (τ (ρ n)))) atTop (𝓝 (φ' (r (τ 0)) v)) := (B.disk_cont _ v hv).tendsto.comp hl'
      have hx2 : x₀ = φ' (r (τ 0)) v := by
        refine tendsto_nhds_unique (hxσ.comp (τ.strictMono.tendsto_atTop.comp hρ.tendsto_atTop)) (hx1.congr fun n => ?_)
        show _ = x (σ (τ (ρ n)))
        rw [h1, hr (ρ n)]
      have hy : y₀ = _ := h₀.unique A B (hx2 ▸ img_closed A B R (r (τ 0)) hv)
      refine ⟨σ ∘ τ ∘ ρ, hy ▸ ?_⟩
      have hm := affSph_closed (b (r (τ 0))) (R.pos (r (τ 0)))
      refine ((((A.disk_cont (r (τ 0))).comp (continuous_affSph _ (R.pos _)).continuousOn hm) v hv).tendsto.comp hl').congr fun n => ?_
      show _ = y (σ (τ (ρ n)))
      rw [h2, hr (ρ n)]; rfl
    · -- in distinct disks: replace the points by the roots
      have hinj : Function.Injective fun n => r (τ n) := fun m n hmn => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hτ m n hlt hmn
        · exact hτ n m hlt hmn.symm
      have hx1 : Tendsto (fun n => φ' (r (τ n)) (w (τ n))) atTop (𝓝 x₀) := (hxσ.comp τ.strictMono.tendsto_atTop).congr fun n => h1 (τ n)
      have hx2 := (B.shrink _ _ hinj (fun n => hc (τ n)) x₀).1 hx1
      obtain ⟨ρ, hρ, hl⟩ := contour_seq A B hx2 h₀
      have hy := (A.shrink (fun n => r (τ (ρ n))) (fun n => atInfinity (affChart (a (r (τ (ρ n)))) (b (r (τ (ρ n))))) (w (τ (ρ n))))
        (hinj.comp hρ.injective) (fun n => affSph_closed _ (R.pos _) (hc _)) y₀).2 hl
      exact ⟨σ ∘ τ ∘ ρ, hy.congr fun n => (h2 _).symm⟩

include A B R in
theorem exists_map : ∃ f : Y' → Y, Continuous f ∧ ∀ x, Img Q Q' φ φ' a b x (f x) := by
  choose f hi using fun x : Y' => Img.total (Q := Q) (φ := φ) (a := a) (b := b) B x
  have := B.metr
  refine ⟨f, continuous_iff_seqContinuous.2 fun x x₀ hx => tendsto_of_subseq_tendsto fun ns hns => ?_, hi⟩
  exact img_seq A B R (fun n => hi (x (ns n))) (hi x₀) (hx.comp hns)

include A B R in
/-- Two spaces which obey the rules with one marked path are homeomorphic by the correspondence. -/
theorem exists_homeo : ∃ Φ : Y' ≃ₜ Y, ∀ x, Img Q Q' φ φ' a b x (Φ x) := by
  obtain ⟨f, hf, hi⟩ := exists_map A B R
  obtain ⟨k, hk, hj⟩ := exists_map B A R.symm
  have hj' : ∀ y, Img Q Q' φ φ' a b (k y) y := fun y => by
    have h := (hj y).symm R.symm
    have e1 : (fun r => ((a r)⁻¹)⁻¹) = a := funext fun r => inv_inv _
    have e2 : (fun r => -(-(b r / a r) / (a r)⁻¹)) = b := funext fun r => by have := (R.pos r).ne'; field_simp
    rwa [e1, e2] at h
  exact ⟨{ toFun := f
           invFun := k
           left_inv := fun x => (hj (f x)).unique B A ((hi x).symm R)
           right_inv := fun y => (hi (k y)).unique A B (hj' y)
           continuous_toFun := hf
           continuous_invFun := hk }, hi⟩

end MoT.S35TP
