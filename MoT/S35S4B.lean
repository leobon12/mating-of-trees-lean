import MoT.S35S4BB
import MoT.S35S4BA

/-!
# Piece 35.S4b: the rules give the full topology (text `49-slide.tex` 214-228)

Main theorem `S35S4B.n35_S4b`. After the shift (`isSlide_shift`) both sides have one code, and the
correspondence `Img` of part B is a bijection. It is continuous by sequences: on the contour by properness, inside one disk by
compactness of the closed disk, along distinct disks by replacing the points by the roots (`img_seq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4B

open Sk35 For

variable {γ : ℝ} {e : Side} {s : Zip.SideCode γ} {X X' : Set Pos} {Q Q' : ℝ → Pos} {Dk Dk' : ℝ → (Sph → Pos) → HField → Prop}

theorem Img.mem (B : IsSlide γ e s X' Q' Dk') {x y : Pos} (h : Img γ Q Q' Dk Dk' x y) : x ∈ X' := by
  rcases h with ⟨t, rfl, -⟩ | ⟨r, φ, φ', a, b, hp, z, hz, rfl, -⟩
  · exact B.union ▸ .inl (mem_range_self t)
  · obtain ⟨g, g', -, h2, -⟩ := hp.ex
    exact (B.closed _ _ _ h2).1 (subset_closure ⟨z, hz, rfl⟩)

variable (A : IsSlide γ e s X Q Dk) (B : IsSlide γ e s X' Q' Dk')
include A B

/-- On the contour, by properness: if `Q' (t n) → x`, a subsequence of the times converges. -/
theorem contour_seq {t : ℕ → ℝ} {x y : Pos} (hx : Tendsto (fun n => Q' (t n)) atTop (𝓝 x)) (h : Img γ Q Q' Dk Dk' x y) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => Q (t (σ n))) atTop (𝓝 y) := by
  have hK : IsCompact (Q' ⁻¹' insert x (range fun n => Q' (t n))) := by
    refine B.proper _ ?_ hx.isCompact_insert_range
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact h.mem B
    · exact B.union ▸ .inl (mem_range_self _)
  obtain ⟨t₀, -, σ, hσ, hl⟩ := hK.tendsto_subseq (x := t) fun n => .inr ⟨n, rfl⟩
  have h1 : x = Q' t₀ := tendsto_nhds_unique (hx.comp hσ.tendsto_atTop) ((B.cont.tendsto t₀).comp hl)
  have h2 : y = Q t₀ := h.unique A B (.inl ⟨t₀, h1, rfl⟩)
  exact ⟨σ, hσ, h2 ▸ (A.cont.tendsto t₀).comp hl⟩

/-- **The sequential test.** -/
theorem img_seq {x y : ℕ → Pos} {x₀ y₀ : Pos} (h : ∀ n, Img γ Q Q' Dk Dk' (x n) (y n)) (h₀ : Img γ Q Q' Dk Dk' x₀ y₀)
    (hx : Tendsto x atTop (𝓝 x₀)) : ∃ σ : ℕ → ℕ, Tendsto (fun n => y (σ n)) atTop (𝓝 y₀) := by
  by_cases hf : ∃ᶠ n in atTop, ∃ t, x n = Q' t ∧ y n = Q t
  · -- infinitely many points on the contour
    obtain ⟨σ, hσ, ht⟩ := extraction_of_frequently_atTop hf
    choose t h1 h2 using ht
    have h3 : Tendsto (fun n => Q' (t n)) atTop (𝓝 x₀) := (hx.comp hσ.tendsto_atTop).congr h1
    obtain ⟨τ, -, hl⟩ := contour_seq A B h3 h₀
    exact ⟨σ ∘ τ, hl.congr fun n => (h2 (τ n)).symm⟩
  · -- else infinitely many in open disks
    have hf' : ∃ᶠ n in atTop, ∃ r φ φ' a b, Pair γ Dk Dk' r φ φ' a b ∧
        ∃ z ∈ IGBlueprint.H, x n = φ' (pt z) ∧ y n = φ (pt (affChart a b z)) :=
      ((not_frequently.1 hf).mono fun n hn => (h n).resolve_left hn).frequently
    obtain ⟨σ, hσ, ht⟩ := extraction_of_frequently_atTop hf'
    choose r φ φ' a b hp z hz h1 h2 using ht
    have hxσ := hx.comp hσ.tendsto_atTop
    have hw : ∀ n, pt (z n) ∈ closure half := fun n => subset_closure ⟨z n, hz n, rfl⟩
    obtain ⟨τ, hτ | hτ⟩ := exists_increasing_or_nonincreasing_subseq (· = ·) r
    · -- all in one disk
      have hr : ∀ n, r (τ n) = r (τ 0) := fun n => by
        rcases n.eq_zero_or_pos with rfl | hn
        · rfl
        · exact (hτ 0 n hn).symm
      have hu : ∀ n, φ (τ n) = φ (τ 0) ∧ φ' (τ n) = φ' (τ 0) ∧ affChart (a (τ n)) (b (τ n)) = affChart (a (τ 0)) (b (τ 0)) :=
        fun n => Pair.unique A B (hr n ▸ hp (τ n)) (hp (τ 0))
      have h0 := hp (τ 0)
      obtain ⟨g, g', hd, hd', -⟩ := h0.ex
      have := Lib.CurveBorel.sph_secondCountable
      obtain ⟨w, hwm, ρ, hρ, hl⟩ := isClosed_closure.isCompact.tendsto_subseq fun n => hw (τ n)
      have hl' : Tendsto (fun n => pt (z (τ (ρ n)))) atTop (𝓝[closure half] w) :=
        tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun n => hw _⟩
      have hx1 : Tendsto (fun n => φ' (τ 0) (pt (z (τ (ρ n))))) atTop (𝓝 (φ' (τ 0) w)) :=
        ((B.closed _ _ _ hd').2 w hwm).tendsto.comp hl'
      have hx2 : x₀ = φ' (τ 0) w := by
        refine tendsto_nhds_unique (hxσ.comp (τ.strictMono.tendsto_atTop.comp hρ.tendsto_atTop)) (hx1.congr fun n => ?_)
        show _ = x (σ (τ (ρ n)))
        rw [h1, (hu (ρ n)).2.1]
      have hy : y₀ = φ (τ 0) (atInfinity (affChart (a (τ 0)) (b (τ 0))) w) :=
        h₀.unique A B (hx2 ▸ img_closed A B h0 hwm)
      refine ⟨σ ∘ τ ∘ ρ, hy ▸ ?_⟩
      have hm := affSph_closed (b (τ 0)) h0.pos
      have hy1 := (((A.closed _ _ _ hd).2.comp (continuous_affSph (b (τ 0)) h0.pos).continuousOn hm) w hwm).tendsto.comp hl'
      refine hy1.congr fun n => ?_
      show φ (τ 0) (pt (affChart (a (τ 0)) (b (τ 0)) (z (τ (ρ n))))) = y (σ (τ (ρ n)))
      rw [h2, (hu (ρ n)).1, (hu (ρ n)).2.2]
    · -- in distinct disks: replace the points by the roots
      have hinj : Function.Injective fun n => r (τ n) := fun m n hmn => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hτ m n hlt hmn
        · exact hτ n m hlt hmn.symm
      choose g g' hd hd' hg using fun n => (hp n).ex
      have hx1 : Tendsto (fun n => φ' (τ n) (pt (z (τ n)))) atTop (𝓝 x₀) :=
        (hxσ.comp τ.strictMono.tendsto_atTop).congr fun n => h1 (τ n)
      have hx2 := (B.shrink _ (fun n => φ' (τ n)) (fun n => g' (τ n)) (fun n => pt (z (τ n))) hinj (fun n => hd' _)
        (fun n => hw _) x₀).1 hx1
      have hx3 : Tendsto (fun n => Q' (r (τ n))) atTop (𝓝 x₀) := hx2.congr fun n => (B.mark _ _ _ (hd' (τ n))).2.2.2
      obtain ⟨ρ, hρ, hl⟩ := contour_seq A B hx3 h₀
      have hy1 : Tendsto (fun n => φ (τ (ρ n)) pole) atTop (𝓝 y₀) := hl.congr fun n => ((A.mark _ _ _ (hd (τ (ρ n)))).2.2.2).symm
      have hy2 := (A.shrink (fun n => r (τ (ρ n))) (fun n => φ (τ (ρ n))) (fun n => g (τ (ρ n)))
        (fun n => pt (affChart (a (τ (ρ n))) (b (τ (ρ n))) (z (τ (ρ n))))) (hinj.comp hρ.injective) (fun n => hd _)
        (fun n => subset_closure ⟨_, aff_mem (hp _).pos (hz _), rfl⟩) y₀).2 hy1
      exact ⟨σ ∘ τ ∘ ρ, hy2.congr fun n => (h2 _).symm⟩

/-- The correspondence as a continuous map from the second side to the first. -/
theorem exists_map : ∃ f : X' → X, Continuous f ∧ ∀ x : X', Img γ Q Q' Dk Dk' x (f x) := by
  choose f hf hi using fun x : X' => Img.total A B x.2
  refine ⟨fun x => ⟨f x, hf x⟩, ?_, hi⟩
  have := B.metr
  refine Continuous.subtype_mk (continuous_iff_seqContinuous.2 fun x x₀ hx => ?_) _
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  exact img_seq A B (fun n => hi (x (ns n))) (hi x₀) (((continuous_subtype_val.tendsto x₀).comp hx).comp hns)

/-- Two sides with one code are homeomorphic by the correspondence. -/
theorem exists_homeo : ∃ Φ : X' ≃ₜ X, ∀ x : X', Img γ Q Q' Dk Dk' x (Φ x) := by
  obtain ⟨f, hf, hi⟩ := exists_map A B
  obtain ⟨g, hg, hj⟩ := exists_map B A
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => Subtype.ext ((hj (f x)).unique B A (hi x).symm)
           right_inv := fun y => Subtype.ext ((hi (g y)).unique A B (hj y).symm)
           continuous_toFun := hf
           continuous_invFun := hg }, hi⟩

omit A B in
/-- **35.S4b [deterministic]. The rules give the full topology**: if two sides satisfy the description and the code of the second is that of the
first shifted by `u`, there is a homeomorphism `Φ` from the second to the first with `Φ(P'(t)) = P(u+t)`, conformal on every disk.
Text `49-slide.tex` 214-228 and 291-304. -/
theorem n35_S4b {e : Side} {s s' : Zip.SideCode γ} {X X' : Set For.Pos} {Q Q' : ℝ → For.Pos}
    {Dk Dk' : ℝ → (Sph → For.Pos) → HField → Prop} (A : IsSlide γ e s X Q Dk) (A' : IsSlide γ e s' X' Q' Dk') (u : ℝ)
    (hs : s' = s.shift u) :
    ∃ Φ : X' ≃ₜ X, (∀ t, ∀ hm : Q' t ∈ X', (Φ ⟨Q' t, hm⟩ : For.Pos) = Q (u + t)) ∧
      ∀ r φ' g', Dk' r φ' g' → ∃ φ g ψ, Dk (u + r) φ g ∧ ConfOnto ψ hWin hWin ∧ g' = chg γ hWin ψ g ∧
        ∀ z ∈ IGBlueprint.H, ∀ hm : φ' (pt z) ∈ X', (Φ ⟨_, hm⟩ : For.Pos) = φ (pt (ψ z)) := by
  subst hs
  have B := isSlide_shift A u
  obtain ⟨Φ, hΦ⟩ := exists_homeo B A'
  refine ⟨Φ, fun t hm => (hΦ _).unique B A' (.inl ⟨t, rfl, rfl⟩), fun r φ' g' hd => ?_⟩
  obtain ⟨φ, g, a, b, ha, h1, h2⟩ := exists_pair B A' hd
  exact ⟨φ, g, affChart a b, h1, confOnto_aff b ha, h2, fun z hz hm =>
    (hΦ _).unique B A' (.inr ⟨r, φ, φ', a, b, ⟨ha, g, g', h1, hd, h2⟩, z, hz, rfl, rfl⟩)⟩

end MoT.S35S4B
