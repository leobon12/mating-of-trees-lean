import MoT.Num.N23_4_Map

/-! # 23.4 (f): the two colours are different

If `E_L = E_R`, the time fibres of `ξ` are those of one tree relation. A proper curve which is onto the plane is then the
contour of a plane with a separating point at every height, which the plane does not have. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.PlaneMap

open MoT.N23

/-- The plane is no real tree: its time fibres along a proper onto curve are not those of one contour. -/
lemma not_treeRel {η : ℝ → ℂ} (hη : IsProperMap η) (hs : Function.Surjective η) {z : ℝ → ℝ} (hz : Continuous z)
    (hf : ∀ s t, η s = η t ↔ (s, t) ∈ Sfc.treeRel z) : False := by
  have q : IsQuotientMap η := hη.isClosedMap.isQuotientMap hη.continuous hs
  set f : ℂ → ℝ := fun x => z (Function.surjInv hs x) with hfd
  have fη : ∀ t, f (η t) = z t := fun t => ((hf _ _).1 (Function.surjInv_eq hs (η t))).1
  have fc : Continuous f := by
    rw [q.continuous_iff, show f ∘ η = z from funext fη]
    exact hz
  have const : ∀ x y : ℂ, f y ≤ f x := by
    intro x y
    by_contra hxy
    obtain ⟨h, hx, hy⟩ := exists_between (not_le.1 hxy)
    obtain ⟨s, rfl⟩ := hs y
    obtain ⟨r, rfl⟩ := hs x
    rw [fη] at hx hy
    set F : Set ℝ := {u | h < z u} with hF
    have Fo : IsOpen F := isOpen_lt continuous_const hz
    set I := connectedComponentIn F s with hI
    have Io : IsOpen I := Fo.connectedComponentIn
    have sI : s ∈ I := mem_connectedComponentIn hy
    have IF : I ⊆ F := connectedComponentIn_subset _ _
    have Ic : I.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have rI : r ∉ I := fun hr => (IF hr).not_gt hx
    have sat : ∀ u v, u ∈ I → η u = η v → v ∈ I := by
      intro u v hu huv
      obtain ⟨_, hmin⟩ := (hf _ _).1 huv
      have sub : uIcc u v ⊆ F := fun w hw => (IF hu).trans_le (hmin w hw)
      have := isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc sub
      rw [← connectedComponentIn_eq hu] at this
      exact this right_mem_uIcc
    have presat : η ⁻¹' (η '' I) = I := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro v ⟨u, hu, huv⟩
      exact sat u v hu huv
    have Uo : IsOpen (η '' I) := by
      rw [← q.isOpen_preimage, presat]
      exact Io
    have Cc : IsClosed (η '' closure I) := hη.isClosedMap _ isClosed_closure
    have edge : ∀ p ∈ closure I, p ∉ I → z p = h := by
      intro p hp hpI
      refine le_antisymm (le_of_not_gt fun hlt => hpI ?_) ?_
      · have op : IsOpen (connectedComponentIn F p) := Fo.connectedComponentIn
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hp _ op (mem_connectedComponentIn hlt)
        have e : connectedComponentIn F p = I :=
          (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
        rw [← e]
        exact mem_connectedComponentIn hlt
      · have cl : IsClosed {u | h ≤ z u} := isClosed_le continuous_const hz
        exact closure_minimal (fun u hu => (show h < z u from IF hu).le) cl hp
    have one : ∀ p ∈ closure I, p ∉ I → ∀ v ∈ closure I, v ∉ I → p < v → η p = η v := by
      intro p hp hpI v hv hvI hpv
      refine (hf _ _).2 ⟨(edge p hp hpI).trans (edge v hv hvI).symm, fun w hw => ?_⟩
      rw [uIcc_of_le hpv.le] at hw
      change z p ≤ z w
      rw [edge p hp hpI]
      rcases eq_or_lt_of_le hw.1 with rfl | h1
      · exact (edge _ hp hpI).ge
      rcases eq_or_lt_of_le hw.2 with rfl | h2
      · exact (edge _ hv hvI).ge
      obtain ⟨i, hi1, hi2⟩ := mem_closure_iff.1 hp (Iio w) isOpen_Iio h1
      obtain ⟨j, hj1, hj2⟩ := mem_closure_iff.1 hv (Ioi w) isOpen_Ioi h2
      exact (show h < z w from IF (Ic.out hi2 hj2 ⟨(show i < w from hi1).le, (show w < j from hj1).le⟩)).le
    obtain ⟨p, hp, hpI⟩ : ∃ p ∈ closure I, p ∉ I := by
      by_contra hc
      push Not at hc
      have cl : IsClosed I := closure_subset_iff_isClosed.1 hc
      rcases isClopen_iff.1 ⟨cl, Io⟩ with h0 | h0
      · rw [h0] at sI
        exact sI
      · exact rI (h0 ▸ mem_univ r)
    have all : η '' closure I ⊆ insert (η p) (η '' I) := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvI : v ∈ I
      · exact Or.inr ⟨v, hvI, rfl⟩
      rcases lt_trichotomy p v with h1 | rfl | h1
      · exact Or.inl (one p hp hpI v hv hvI h1).symm
      · exact Or.inl rfl
      · exact Or.inl (one v hv hvI p hp hpI h1)
    have conn : IsPreconnected ({η p}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (η p)).isPreconnected
    have pU : η p ∉ η '' I := fun ⟨u, hu, hup⟩ => hpI (sat u p hu hup)
    have xC : η r ∉ η '' closure I := by
      rintro ⟨v, hv, hvr⟩
      have h1 : h ≤ z v := closure_minimal (fun u hu => (show h < z u from IF hu).le)
        (isClosed_le continuous_const hz) hv
      have h2 : z v = z r := ((hf _ _).1 hvr).1
      linarith
    have cover : ({η p}ᶜ : Set ℂ) ⊆ η '' I ∪ (η '' closure I)ᶜ := by
      intro w hw
      by_cases h1 : w ∈ η '' closure I
      · exact Or.inl ((all h1).resolve_left hw)
      · exact Or.inr h1
    have yp : η s ∈ ({η p}ᶜ : Set ℂ) := fun h1 => pU (h1 ▸ ⟨s, sI, rfl⟩)
    have xp : η r ∈ ({η p}ᶜ : Set ℂ) := fun h1 => xC (h1 ▸ ⟨p, hp, rfl⟩)
    obtain ⟨w, _, hw1, hw2⟩ := conn _ _ Uo Cc.isOpen_compl cover ⟨_, yp, s, sI, rfl⟩ ⟨_, xp, xC⟩
    exact hw2 (image_mono subset_closure hw1)
  have zc : ∀ s t, z s = z t := fun s t => by
    rw [← fη, ← fη]
    exact le_antisymm (const _ _) (const _ _)
  have ηc : ∀ s t, η s = η t := fun s t => (hf _ _).2 ⟨zc s t, fun u _ => (zc s u).le⟩
  obtain ⟨s, h0⟩ := hs 0
  obtain ⟨t, h1⟩ := hs 1
  exact zero_ne_one (h0.symm.trans ((ηc s t).trans h1))

variable {γ : ℝ} {A : Contour → ℝ → ℝ × ℝ}

/-- The two colours differ, from the statement on time fibres. -/
theorem colours_of_fibres (hγ : γ ∈ Ioo 0 2) (hAc : ∀ c, Continuous (A c))
    (hfib : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ s t : ℝ,
      c.η s = c.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.linkRel ⟨A c, hAc c⟩ univ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, relOf A .left c ≠ relOf A .right c := by
  filter_upwards [MoT.Sfc.curveLaw_good hγ, hfib] with c good fib heq
  set z : ℝ → ℝ := fun t => Sfc.coord .left (A c t) with hzd
  have zc : Continuous z := continuous_fst.comp (hAc c)
  have same : ∀ i, relOf A i c = Sfc.treeRel z := by
    intro i
    cases i
    · rfl
    · exact heq.symm
  have refl : ∀ s, (s, s) ∈ Sfc.treeRel z := fun s => ⟨rfl, fun u hu => by
    rw [uIcc_self, mem_singleton_iff] at hu
    rw [hu]⟩
  have trans : ∀ s t u, (s, t) ∈ Sfc.treeRel z → (t, u) ∈ Sfc.treeRel z → (s, u) ∈ Sfc.treeRel z := by
    rintro s t u ⟨h1, m1⟩ ⟨h2, m2⟩
    refine ⟨h1.trans h2, fun v hv => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc hv with h | h
    · exact m1 v h
    · exact h1.le.trans (m2 v h)
  have chain : ∀ n, ∀ p ∈ MoT.Pf.S21_H4.chain ⟨A c, hAc c⟩ univ n, p ∈ Sfc.treeRel z := by
    intro n
    induction n with
    | zero =>
      rintro ⟨s, t⟩ ⟨_, h⟩
      change s = t at h
      subst h
      exact refl s
    | succ n ih =>
      rintro p (hp | ⟨t, h1, _, _, i, h2⟩)
      · exact ih p hp
      · change (t, p.2) ∈ relOf A i c at h2
        rw [same i] at h2
        exact trans _ _ _ (ih _ h1) h2
  refine not_treeRel (isProperMap_curve good.1) good.1.2.1 zc fun s t => ?_
  rw [fib]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact chain n _ hn
  · intro h
    refine mem_iUnion.2 ⟨1, Or.inr ⟨s, ⟨mem_univ _, rfl⟩, mem_univ _, mem_univ _, .left, h⟩⟩

end MoT.N23.PlaneMap
