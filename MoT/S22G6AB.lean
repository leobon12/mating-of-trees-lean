import MoT.S31B2AB
import MoT.S12E1E
import MoT.SfcSides

/-!
# 22.G6a, part B: the first-hit chart is a Borel function of the bead; chains with one bead; a block in a dilated chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S22G6A

variable {γ : ℝ}

/-- **The first-hit chart of a decorated bead**, for every thick wedge and every curve: one Borel map `R`, right on a measurable set `D` of beads.
(`S31B2A.exists_chart` with any weight.) -/
theorem exists_slice {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    ∃ (D : Set (DBead γ 1)) (R : DBead γ 1 → Dec hWin 1), MeasurableSet D ∧ Measurable R ∧ (∀ b ∈ D, DBead.mk γ (R b) = b) ∧
      ∀ᵐ h ∂thickField γ W, ∀ c, DBead.mk γ (h, c) ∈ D ∧ R (DBead.mk γ (h, c)) = (h, c) := by
  have := S05M5.std_dec (n := 1)
  obtain ⟨A, a1, a2, a3⟩ := ae_iff_exists_measurableSet_conull (S31B2A.ae_firstHit (γ := γ) hγ hW)
  set S : Set (Dec hWin 1) := Prod.fst ⁻¹' A with hS
  have hSm : MeasurableSet S := measurable_fst a2
  have hT : Measurable fun q : ℝ × Dec hWin 1 => S05M5.act γ q.1 q.2 := S05M5.measurable_act measurable_fst measurable_snd
  have act0 : ∀ p : Dec hWin 1, S05M5.act γ 0 p = p := fun p => by
    unfold S05M5.act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  have rig : ∀ p ∈ S, ∀ t, S05M5.act γ t p ∈ S → t = 0 := fun p hp t ht => S31B2A.firstHit_rigid (a1 _ hp) (a1 _ ht)
  obtain ⟨hD, r, hr, hr'⟩ := S31B2A.exists_section (mk := DBead.mk γ (n := 1)) (S := S) (fun _ h => h) hT
    (fun x y => ⟨S05M5.mk_eq_act, by rintro ⟨g, rfl⟩; exact (S05M5.mk_act g x).symm⟩) hSm
    (by
      rintro ⟨t, p⟩ ⟨-, hp⟩ ⟨t', p'⟩ ⟨-, hp'⟩ h
      have h3 : S05M5.act γ t p = S05M5.act γ t' p' := h
      have h4 : S05M5.act γ (t + -t') p = p' := by rw [← S05M5.act_act, h3, S05M5.act_act, add_neg_cancel, act0]
      have h5 := rig p hp (t + -t') (h4 ▸ hp')
      rw [h5, act0] at h4
      exact Prod.ext (by show t = t'; linarith) h4)
    (fun x hx y hy h => by
      obtain ⟨t, rfl⟩ := S05M5.mk_eq_act h
      rw [rig x hx t hy, act0])
  refine ⟨_, r, hD, hr, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hr' x hx]
  · filter_upwards [a3] with h hh c
    have hx : ((h, c) : Dec hWin 1) ∈ S := hh
    exact ⟨⟨_, hx, rfl⟩, hr' _ hx⟩

/-! ## Chains with one object -/

section Chains

variable {X : Type}

theorem single_iff {r : RawChain X} {b : X} :
    Chain.mk r = Chain.mk (RawChain.single b) ↔ ∃ n l, r n = some (l, b) ∧ ∀ m, m ≠ n → r m = none := by
  have s0 : ∀ k : {n // ((RawChain.single b : RawChain X) n).isSome}, k.1 = 0 := fun k => by
    by_contra h
    have := k.2
    simp [RawChain.single, h] at this
  constructor
  · intro h
    obtain ⟨e, h1, -⟩ := Quotient.exact h
    let z : {n // ((RawChain.single b : RawChain X) n).isSome} := ⟨0, by simp [RawChain.single]⟩
    have hz : ∀ k, k = z := fun k => Subtype.ext (s0 k)
    refine ⟨(e.symm z).1, ((r (e.symm z).1).get (e.symm z).2).1, ?_, fun m hm => ?_⟩
    · have h2 := h1 (e.symm z)
      have h3 : ∀ k : {n // ((RawChain.single b : RawChain X) n).isSome}, (((RawChain.single b : RawChain X) k.1).get k.2).2 = b := fun k => by
        rw [hz k]; simp [z, RawChain.single]
      rw [h3] at h2
      have h4 : r (e.symm z).1 = some ((r (e.symm z).1).get (e.symm z).2) := (Option.some_get _).symm
      exact h4.trans (congrArg some (Prod.ext rfl h2))
    · by_contra hne
      have hs : (r m).isSome := Option.isSome_iff_ne_none.2 hne
      apply hm
      have : (⟨m, hs⟩ : {n // (r n).isSome}) = e.symm z := e.injective (by rw [hz (e ⟨m, hs⟩), hz (e (e.symm z))])
      exact congrArg Subtype.val this
  · rintro ⟨n, l, h1, h2⟩
    have hr : ∀ k : {n // (r n).isSome}, k.1 = n := fun k => by
      by_contra h
      have := k.2
      rw [h2 _ h] at this
      simp at this
    refine Quotient.sound ⟨⟨fun _ => ⟨0, by simp [RawChain.single]⟩, fun _ => ⟨n, by rw [h1]; rfl⟩, fun k => Subtype.ext (hr k).symm,
      fun k => Subtype.ext (s0 k).symm⟩, fun k => ?_, fun k m => ?_⟩
    · obtain ⟨k, hk⟩ := k
      obtain rfl : k = n := hr ⟨k, hk⟩
      simp [RawChain.single, h1]
    · have : k = m := Subtype.ext ((hr k).trans (hr m).symm)
      subst this
      simp

variable [MeasurableSpace X]

theorem measurable_only {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet {C : Chain X | ∃ b ∈ B, C = Chain.mk (RawChain.single b)} := by
  have hs : MeasurableSet (some '' (univ ×ˢ B) : Set (Option (ℝ × X))) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, MeasurableSet.univ.prod hB, rfl⟩)
  have hn : MeasurableSet ({none} : Set (Option (ℝ × X))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have e : (Chain.mk : RawChain X → Chain X) ⁻¹' {C : Chain X | ∃ b ∈ B, C = Chain.mk (RawChain.single b)} =
      ⋃ n : ℕ, ((fun r : RawChain X => r n) ⁻¹' (some '' (univ ×ˢ B)) ∩ ⋂ m : ℕ, ⋂ _ : m ≠ n, (fun r : RawChain X => r m) ⁻¹' {none}) := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_singleton_iff]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨n, l, h1, h2⟩ := single_iff.1 h
      exact ⟨n, ⟨(l, b), ⟨mem_univ _, hb⟩, h1.symm⟩, h2⟩
    · rintro ⟨n, ⟨⟨l, b⟩, ⟨-, hb⟩, h1⟩, h2⟩
      exact ⟨b, hb, single_iff.2 ⟨n, l, h1.symm, h2⟩⟩
  have hm : MeasurableSet ((Chain.mk : RawChain X → Chain X) ⁻¹' {C : Chain X | ∃ b ∈ B, C = Chain.mk (RawChain.single b)}) := by
    rw [e]
    exact MeasurableSet.iUnion fun n => (measurable_pi_apply n hs).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => measurable_pi_apply m hn)
  exact hm

omit [MeasurableSpace X] in
theorem single_inj {b b' : X} (h : Chain.mk (RawChain.single b) = Chain.mk (RawChain.single b')) : b = b' := by
  obtain ⟨n, l, h1, -⟩ := single_iff.1 h
  by_cases hn : n = 0
  · simp [RawChain.single, hn] at h1; exact h1.2
  · simp [RawChain.single, hn] at h1

/-- **The object of a chain with one object** is a Borel function of the chain. -/
theorem exists_only [Inhabited X] : ∃ f : Chain X → X, Measurable f ∧ ∀ b, f (Chain.mk (RawChain.single b)) = b := by
  classical
  let f : Chain X → X := fun C => if h : ∃ b, C = Chain.mk (RawChain.single b) then h.choose else default
  have hf : ∀ b, f (Chain.mk (RawChain.single b)) = b := fun b => by
    have h : ∃ b', (Chain.mk (RawChain.single b) : Chain X) = Chain.mk (RawChain.single b') := ⟨b, rfl⟩
    have h1 : f (Chain.mk (RawChain.single b)) = h.choose := dite_eq_left h
    rw [h1]; exact (single_inj h.choose_spec).symm
  refine ⟨f, fun B hB => ?_, hf⟩
  have e : f ⁻¹' B = {C | ∃ b ∈ B, C = Chain.mk (RawChain.single b)} ∪
      ({C | ∃ b ∈ (univ : Set X), C = Chain.mk (RawChain.single b)}ᶜ ∩ {_C | default ∈ B}) := by
    ext C
    by_cases h : ∃ b, C = Chain.mk (RawChain.single b)
    · obtain ⟨b, rfl⟩ := h
      simp only [mem_preimage, hf, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      constructor
      · intro hb; exact Or.inl ⟨b, hb, rfl⟩
      · rintro (⟨b', hb', h⟩ | ⟨h, -⟩)
        · rwa [single_inj h]
        · exact absurd ⟨b, mem_univ _, rfl⟩ h
    · have h1 : f C = default := dite_eq_right h
      simp only [mem_preimage, h1, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      constructor
      · intro hb; exact Or.inr ⟨fun ⟨b, _, hb'⟩ => h ⟨b, hb'⟩, hb⟩
      · rintro (⟨b, -, hb⟩ | ⟨-, hb⟩)
        · exact absurd ⟨b, hb⟩ h
        · exact hb
  rw [e]
  exact (measurable_only hB).union ((measurable_only MeasurableSet.univ).compl.inter (MeasurableSet.const _))

end Chains

/-! ## A block in a dilated chart -/

theorem block_mul {h : PlaneField} {A : Curve} {V : Region} {p : Dec hWin 1} (hb : Sfc.IsBlock γ h A V p) (hV : pole ∉ V) {a : ℝ} (ha : 0 < a) :
    Sfc.IsBlock γ h A V (mulDec γ (a : ℂ) p) := by
  obtain ⟨f, x, y, hf, h1, h2, h3, h4, h5⟩ := hb
  obtain ⟨-, d1, d2⟩ := S13C0.chart_fin hf hV
  have hH : points hWin = H := Lib.N4_1.points_hWin
  have hcf : Conf (localCoord f) hWin ⊤ := ⟨by rw [hH]; exact d1, by rw [hH]; exact d2.injOn, fun _ _ => trivial⟩
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set g : SphereMap := atInfinity (mulChart (a : ℂ)⁻¹) with hg
  have gc : Continuous g := continuous_mulSph (inv_ne_zero ha0)
  have ginv : dilation a ∘ g = id := by
    have := mulSph_comp (a : ℂ) (a : ℂ)⁻¹
    rw [mul_inv_cancel₀ ha0, mulSph_one] at this
    exact this
  have gh : g '' closure half = closure half := by
    have e1 : g = dilation a⁻¹ := by rw [hg, ← Complex.ofReal_inv]; rfl
    have h6 := (Lib.N14_2.dilationHomeo (inv_pos.2 ha)).image_closure half
    have h7 : (Lib.N14_2.dilationHomeo (inv_pos.2 ha) : Sph → Sph) = dilation a⁻¹ := rfl
    rw [h7, Lib.PocketExist.image_dil_half (inv_pos.2 ha)] at h6
    rw [e1]; exact h6
  have hc := S12E1.chart_dil ha hf
  refine ⟨f ∘ dilation a, x, y, hc, ?_, ?_, ?_, ?_, ?_⟩
  · show chg γ hWin (mulChart a) p.1 = _
    rw [h1, chg_comp γ hcf (conf_mul_half ha)]
    rfl
  · show ((p.2 0).map g).start = _
    rw [Lib.N53_2Fin.start_map_on gc.continuousOn, h2]
    show pt ((a : ℂ)⁻¹ * 0) = _
    rw [mul_zero]
  · show ((p.2 0).map g).finish = _
    rw [Lib.N15_4Fin.finish_map_on gc.continuousOn h4.le, h3]
    rfl
  · show ((p.2 0).map g).trace = _
    rw [Lib.N53_2Fin.trace_map_on gc.continuousOn, h4, gh]
  · show ((p.2 0).map g).map (f ∘ dilation a) = _
    have hcont : ContinuousOn (f ∘ dilation a) (g '' (p.2 0).trace) := by rw [h4, gh]; exact hc.1.2
    rw [Lib.N67_1Fin.map_map' gc.continuousOn hcont, Function.comp_assoc, ginv, Function.comp_id, h5]

/-- **A half with one block, in a dilated chart.** -/
theorem half_mul {h : PlaneField} {c : Contour} {t : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} (hr : Sfc.IsHalf γ h c t e r) {n : ℕ} {l : ℝ}
    {p : Dec hWin 1} (hn : r n = some (l, p)) (ho : ∀ m, m ≠ n → r m = none) {a : ℝ} (ha : 0 < a) :
    Sfc.IsHalf γ h c t e fun n => if n = 0 then some (l, mulDec γ (a : ℂ) p) else none := by
  obtain ⟨V, h1, h2⟩ := hr
  obtain ⟨c1, c2, c3⟩ := h1 n l p hn
  have hV : pole ∉ V n := fun hx => by
    obtain ⟨z, -, e⟩ := c1
    rw [e] at hx
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hx
    exact OnePoint.coe_ne_infty w hw
  refine ⟨fun _ => V n, fun m l' p' hm => ?_, fun U hU => ?_⟩
  · by_cases h0 : m = 0
    · replace hm : (if m = 0 then some (l, mulDec γ (a : ℂ) p) else none) = some (l', p') := hm
      rw [ite_eq_left h0] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      exact ⟨c1, c2, block_mul c3 hV ha⟩
    · replace hm : (if m = 0 then some (l, mulDec γ (a : ℂ) p) else none) = some (l', p') := hm
      rw [ite_eq_right h0] at hm; exact absurd hm (by simp)
  · obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := h2 U hU
    have hmn : m = n := by
      by_contra hne
      rw [ho m hne] at hm1
      simp at hm1
    refine ⟨0, ⟨by simp, hmn ▸ hm2⟩, fun k hk => ?_⟩
    by_contra h0
    have := hk.1
    simp [h0] at this

end MoT.S22G6A
