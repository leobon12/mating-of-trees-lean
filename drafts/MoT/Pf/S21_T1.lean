/-
Totally disconnected sets do not separate: if two sets which are closed in a set homeomorphic to
the plane cover it, and meet in countably many compact totally disconnected sets, then one of them
is everything.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Separation.Profinite
import QuantumZipper.Proofs.Complex.TopoJaniszewski

set_option autoImplicit false

open Set Metric Topology

namespace MoT.Pf.S21_T1

/-- A compact set covered by countably many compact totally disconnected sets is totally
disconnected. -/
private lemma td_of_cover (K : Set ℂ) (hK : IsCompact K) (F : ℕ → Set ℂ)
    (hF : ∀ n, IsCompact (F n)) (hFt : ∀ n, IsTotallyDisconnected (F n))
    (hKF : K ⊆ ⋃ n, F n) : IsTotallyDisconnected K := by
  intro C hCK hC x hx y hy
  by_contra hxy
  set C' := closure C with hC'
  have hC'K : C' ⊆ K := closure_minimal hCK hK.isClosed
  have hC'c : IsCompact C' := hK.of_isClosed_subset isClosed_closure hC'K
  have : CompactSpace C' := isCompact_iff_compactSpace.1 hC'c
  have : PreconnectedSpace C' := isPreconnected_iff_preconnectedSpace.1 hC.closure
  have : Nonempty C' := ⟨⟨x, subset_closure hx⟩⟩
  set f : ℕ → Set C' := fun n => Subtype.val ⁻¹' F n with hf
  have hfc : ∀ n, IsClosed (f n) := fun n => (hF n).isClosed.preimage continuous_subtype_val
  have hfU : ⋃ n, f n = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hKF (hC'K z.2))
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hfc hfU
  obtain ⟨w, hwz⟩ : ∃ w : C', w ≠ z := by
    by_cases h : (⟨x, subset_closure hx⟩ : C') = z
    · refine ⟨⟨y, subset_closure hy⟩, fun h' => hxy ?_⟩
      exact congrArg Subtype.val (h.trans h'.symm)
    · exact ⟨_, h⟩
  set U : Set C' := interior (f n) ∩ {w}ᶜ with hU
  have hUo : IsOpen U := isOpen_interior.inter isOpen_compl_singleton
  have hUf : U ⊆ f n := inter_subset_left.trans interior_subset
  have : CompactSpace (f n) := isCompact_iff_compactSpace.1 (hfc n).isCompact
  have : TotallyDisconnectedSpace (f n) := by
    refine totallyDisconnectedSpace_subtype_iff.2
      (isTotallyDisconnected_of_image (f := Subtype.val) continuous_subtype_val.continuousOn
        Subtype.val_injective fun t ht => hFt n t (ht.trans ?_))
    rintro _ ⟨c, hc, rfl⟩
    exact hc
  obtain ⟨V, hV, hzV, hVU⟩ := compact_exists_isClopen_in_isOpen (x := (⟨z, interior_subset hz⟩ : f n))
    (hUo.preimage continuous_subtype_val) ⟨hz, hwz.symm⟩
  set V' : Set C' := Subtype.val '' V with hV'
  have hV'U : V' ⊆ U := image_subset_iff.2 hVU
  have hV'c : IsClosed V' := (hfc n).isClosedEmbedding_subtypeVal.isClosedMap _ hV.isClosed
  have hV'o : IsOpen V' := by
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV.isOpen
    have : V' = W ∩ U := by
      apply Subset.antisymm
      · refine subset_inter ?_ hV'U
        rintro _ ⟨v, hv, rfl⟩
        rw [← hWV] at hv
        exact hv
      · rintro v ⟨hvW, hvU⟩
        refine ⟨⟨v, hUf hvU⟩, ?_, rfl⟩
        rw [← hWV]
        exact hvW
    rw [this]
    exact hW.inter hUo
  have huniv : V' = univ := IsClopen.eq_univ ⟨hV'c, hV'o⟩ ⟨z, _, hzV, rfl⟩
  have hw : w ∈ U := hV'U (huniv ▸ mem_univ w)
  exact hw.2 rfl

/-- The image of a compact totally disconnected set under an injective continuous map is totally
disconnected. -/
private lemma td_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    {F : Set α} {f : α → β} (hF : IsCompact F) (hFt : IsTotallyDisconnected F)
    (hf : ContinuousOn f F) (hinj : InjOn f F) : IsTotallyDisconnected (f '' F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  have he : IsClosedEmbedding (F.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding hinj.injective
  have := he.isEmbedding.isTotallyDisconnected_range.2 (totallyDisconnectedSpace_subtype_iff.2 hFt)
  rwa [range_domRestrict] at this

/-- The outside of a closed disk is connected. -/
private lemma preconnected_compl_disk (c : ℂ) (r : ℝ) :
    IsPreconnected (closedBall c r)ᶜ := by
  have : (closedBall c r)ᶜ =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioi r ×ˢ univ) := by
    apply Subset.antisymm
    · intro z hz
      rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] at hz
      refine ⟨(‖z - c‖, (z - c).arg), ⟨hz, mem_univ _⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le ht (le_abs_self t)
  rw [this]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- A compact totally disconnected set does not separate the plane. -/
private lemma joined_compl (K : Set ℂ) (hK : IsCompact K) (hKt : IsTotallyDisconnected K)
    (a b : ℂ) (ha : a ∉ K) (hb : b ∉ K) : b ∈ connectedComponentIn Kᶜ a := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 hKt
  obtain ⟨εa, hεa, hBa⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl a ha
  obtain ⟨εb, hεb, hBb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl b hb
  set r := min εa εb / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hεa hεb)
  have hfar : ∀ (c : ℂ) (ε : ℝ), r < ε → ball c ε ⊆ Kᶜ → ∀ k ∈ K, c ∉ closedBall k r := by
    intro c ε hrε hc k hk hck
    refine hc ?_ hk
    rw [mem_ball, dist_comm]
    exact lt_of_le_of_lt (mem_closedBall.1 hck) hrε
  have hra : r < εa := lt_of_lt_of_le (half_lt_self (lt_min hεa hεb)) (min_le_left _ _)
  have hrb : r < εb := lt_of_lt_of_le (half_lt_self (lt_min hεa hεb)) (min_le_right _ _)
  have hV : ∀ x : K, ∃ V : Set K, IsClopen V ∧ x ∈ V ∧ V ⊆ ball x r := fun x =>
    compact_exists_isClopen_in_isOpen isOpen_ball (mem_ball_self hr0)
  choose V hVc hxV hVb using hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hVc x).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  have key : ∀ s : Finset K,
      b ∈ connectedComponentIn (Subtype.val '' ⋃ x ∈ s, V x)ᶜ a := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    | insert x s _ ih =>
      set U : Set K := ⋃ y ∈ s, V y with hU
      have hUc : IsClopen U := isClopen_biUnion_finset fun y _ => hVc y
      have hun : (⋃ y ∈ insert x s, V y) = U ∪ (V x \ U) := by
        rw [Finset.set_biUnion_insert, union_sdiff_self, union_comm]
      have hsub : Subtype.val '' (V x \ U) ⊆ closedBall (x : ℂ) r := by
        rintro _ ⟨v, hv, rfl⟩
        exact ball_subset_closedBall (show dist v x < r from hVb x hv.1)
      have haD : a ∉ closedBall (x : ℂ) r := hfar a εa hra hBa x x.2
      have hbD : b ∉ closedBall (x : ℂ) r := hfar b εb hrb hBb x x.2
      have hab : b ∈ connectedComponentIn (Subtype.val '' (V x \ U))ᶜ a :=
        connectedComponentIn_mono a (compl_subset_compl.2 hsub)
          ((preconnected_compl_disk _ _).subset_connectedComponentIn haD Subset.rfl hbD)
      have hKa : ∀ W : Set K, a ∉ Subtype.val '' W := by
        rintro W ⟨v, -, rfl⟩
        exact ha v.2
      have hKb : ∀ W : Set K, b ∉ Subtype.val '' W := by
        rintro W ⟨v, -, rfl⟩
        exact hb v.2
      rw [hun, image_union]
      refine QuantumZipper.CA.Topo.janiszewski
        (hUc.isClosed.isCompact.image continuous_subtype_val)
        (((hVc x).isClosed.inter hUc.compl.isClosed).isCompact.image continuous_subtype_val)
        ?_ ?_ ?_ ih hab
      · rw [← image_inter Subtype.val_injective, inter_sdiff_self, image_empty]
        exact isPreconnected_empty
      · exact fun h => h.elim (hKa _) (hKa _)
      · exact fun h => h.elim (hKb _) (hKb _)
  have huniv : (⋃ x ∈ t, V x) = univ := eq_univ_of_univ_subset ht
  have := key t
  rwa [huniv, image_univ, Subtype.range_coe] at this

/-- The complement of a closed set covered by countably many compact totally disconnected subsets
of it is connected. -/
private lemma preconnected_compl (Z : Set ℂ) (hZ : IsClosed Z) (F : ℕ → Set ℂ)
    (hF : ∀ n, IsCompact (F n)) (hFt : ∀ n, IsTotallyDisconnected (F n))
    (hFZ : ∀ n, F n ⊆ Z) (hZF : Z ⊆ ⋃ n, F n) : IsPreconnected Zᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  obtain ⟨p, hpZ, hpab⟩ : ∃ p, p ∈ Zᶜ ∧ p ∉ ({a, b} : Set ℂ) := by
    have hinf : (Zᶜ).Infinite := infinite_of_mem_nhds a (hZ.isOpen_compl.mem_nhds ha)
    exact (hinf.sdiff (toFinite {a, b})).nonempty
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hpab
  set ψ : ℂ → ℂ := fun z => (z - p)⁻¹ with hψ
  set g : ℂ → ℂ := fun w => p + w⁻¹ with hg
  have hgψ : ∀ z, g (ψ z) = z := fun z => by simp [hg, hψ]
  have hψg : ∀ w, ψ (g w) = w := fun w => by simp [hg, hψ]
  have hgc : ContinuousOn g {0}ᶜ := continuousOn_const.add continuousOn_inv₀
  have hψc : ∀ s : Set ℂ, p ∉ s → ContinuousOn ψ s := fun s hs =>
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 fun h => by
      change z = p at h
      exact hs (h ▸ hz)
  have hψinj : Function.Injective ψ := fun u v h => by rw [← hgψ u, ← hgψ v, h]
  set K : Set ℂ := insert 0 (ψ '' Z) with hK
  have hKc : Kᶜ = {0}ᶜ ∩ g ⁻¹' Zᶜ := by
    ext w
    simp only [hK, mem_compl_iff, mem_insert_iff, not_or, mem_inter_iff, mem_singleton_iff,
      mem_preimage]
    refine and_congr_right fun _ => not_congr ⟨?_, fun h => ⟨g w, h, hψg w⟩⟩
    rintro ⟨z, hz, rfl⟩
    rwa [hgψ]
  have hKcompact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [← isOpen_compl_iff, hKc]
      exact hgc.isOpen_inter_preimage isOpen_compl_singleton hZ.isOpen_compl
    · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl p hpZ
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset ?_
      rintro w (rfl | ⟨z, hz, rfl⟩)
      · exact mem_closedBall_self (inv_nonneg.2 hε.le)
      · have h : ε ≤ ‖z - p‖ := by
          by_contra h
          exact hB (mem_ball_iff_norm.2 (not_le.1 h)) hz
        rw [mem_closedBall_zero_iff, hψ]
        simp only [norm_inv]
        exact inv_anti₀ hε h
  have hKt : IsTotallyDisconnected K := by
    let H : ℕ → Set ℂ := fun n => Nat.casesOn n {0} fun m => ψ '' F m
    have hpF : ∀ m, p ∉ F m := fun m h => hpZ (hFZ m h)
    refine td_of_cover K hKcompact H (fun n => ?_) (fun n => ?_) ?_
    · cases n with
      | zero => exact isCompact_singleton
      | succ m => exact (hF m).image_of_continuousOn (hψc _ (hpF m))
    · cases n with
      | zero => exact isTotallyDisconnected_singleton
      | succ m => exact td_image (hF m) (hFt m) (hψc _ (hpF m)) hψinj.injOn
    · rintro w (rfl | ⟨z, hz, rfl⟩)
      · exact mem_iUnion.2 ⟨0, rfl⟩
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (hZF hz)
        exact mem_iUnion.2 ⟨m + 1, z, hm, rfl⟩
  have hmem : ∀ z, z ∉ Z → z ≠ p → ψ z ∉ K := by
    intro z hz hzp
    change ψ z ∈ Kᶜ
    rw [hKc]
    refine ⟨inv_ne_zero (sub_ne_zero.2 hzp), ?_⟩
    change g (ψ z) ∈ Zᶜ
    rwa [hgψ]
  have haK := hmem a ha (Ne.symm hpab.1)
  have hbK := hmem b hb (Ne.symm hpab.2)
  have hj := joined_compl K hKcompact hKt _ _ haK hbK
  set C := connectedComponentIn Kᶜ (ψ a) with hC
  have hCK : C ⊆ {0}ᶜ ∩ g ⁻¹' Zᶜ := hKc ▸ connectedComponentIn_subset _ _
  refine ⟨g '' C, image_subset_iff.2 (hCK.trans inter_subset_right),
    ⟨ψ a, mem_connectedComponentIn haK, hgψ a⟩, ⟨ψ b, hj, hgψ b⟩,
    isPreconnected_connectedComponentIn.image g (hgc.mono (hCK.trans inter_subset_left))⟩

/-- **Totally disconnected sets do not separate.** -/
theorem T1_totallyDisconnected (D : Set ℂ) (hD : Nonempty (D ≃ₜ ℂ)) (E : ℕ → Set ℂ)
    (hE : ∀ n, IsCompact (E n)) (hEt : ∀ n, IsTotallyDisconnected (E n)) (X Y : Set ℂ)
    (hX : closure X ∩ D ⊆ X) (hY : closure Y ∩ D ⊆ Y) (hXY : X ∪ Y = D)
    (hZ : X ∩ Y ⊆ ⋃ n, E n) :
    IsPreconnected (D \ (X ∩ Y)) ∧ (X = D ∨ Y = D) := by
  obtain ⟨φ⟩ := hD
  have hcl : ∀ W : Set ℂ, closure W ∩ D ⊆ W → IsClosed (φ '' (Subtype.val ⁻¹' W)) := by
    intro W hW
    refine φ.isClosed_image.2 ?_
    have : (Subtype.val ⁻¹' W : Set D) = Subtype.val ⁻¹' closure W :=
      Subset.antisymm (preimage_mono subset_closure) fun d hd => hW ⟨hd, d.2⟩
    rw [this]
    exact isClosed_closure.preimage continuous_subtype_val
  set X₀ : Set ℂ := φ '' (Subtype.val ⁻¹' X) with hX₀
  set Y₀ : Set ℂ := φ '' (Subtype.val ⁻¹' Y) with hY₀
  have hmemX : ∀ d : D, φ d ∈ X₀ ↔ (d : ℂ) ∈ X := fun d => φ.injective.mem_set_image
  have hmemY : ∀ d : D, φ d ∈ Y₀ ↔ (d : ℂ) ∈ Y := fun d => φ.injective.mem_set_image
  have hcover : ∀ z, z ∈ X₀ ∨ z ∈ Y₀ := by
    intro z
    obtain ⟨d, rfl⟩ := φ.surjective z
    rw [hmemX, hmemY, ← mem_union, hXY]
    exact d.2
  set Z : Set ℂ := X₀ ∩ Y₀ with hZ₀
  have hZc : IsClosed Z := (hcl X hX).inter (hcl Y hY)
  set F : ℕ → Set ℂ := fun m =>
    φ '' (φ.symm '' (Z ∩ closedBall 0 (m.unpair.2 : ℝ)) ∩ Subtype.val ⁻¹' E m.unpair.1) with hF
  have hsrc : ∀ m : ℕ, IsCompact (φ.symm '' (Z ∩ closedBall 0 (m.unpair.2 : ℝ)) ∩
      Subtype.val ⁻¹' E m.unpair.1) := fun m =>
    (((isCompact_closedBall _ _).inter_left hZc).image φ.symm.continuous).inter_right
      ((hE _).isClosed.preimage continuous_subtype_val)
  have hsrct : ∀ m : ℕ, IsTotallyDisconnected (φ.symm '' (Z ∩ closedBall 0 (m.unpair.2 : ℝ)) ∩
      Subtype.val ⁻¹' E m.unpair.1) := by
    intro m
    refine isTotallyDisconnected_of_image (f := Subtype.val) continuous_subtype_val.continuousOn
      Subtype.val_injective fun t ht => hEt m.unpair.1 t (ht.trans ?_)
    rintro _ ⟨d, hd, rfl⟩
    exact hd.2
  have hFZ : ∀ m, F m ⊆ Z := by
    rintro m _ ⟨d, ⟨⟨z, hz, rfl⟩, -⟩, rfl⟩
    rw [φ.apply_symm_apply]
    exact hz.1
  have hZF : Z ⊆ ⋃ m, F m := by
    intro z hz
    have hzXY : (φ.symm z : ℂ) ∈ X ∩ Y := by
      rw [mem_inter_iff, ← hmemX, ← hmemY, φ.apply_symm_apply]
      exact hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hZ hzXY)
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    refine mem_iUnion.2 ⟨Nat.pair n k, φ.symm z, ?_, φ.apply_symm_apply z⟩
    simp only [Nat.unpair_pair]
    exact ⟨⟨z, ⟨hz, mem_closedBall_zero_iff.2 hk⟩, rfl⟩, hn⟩
  have hpre : IsPreconnected Zᶜ := preconnected_compl Z hZc F
    (fun m => (hsrc m).image φ.continuous)
    (fun m => td_image (hsrc m) (hsrct m) φ.continuous.continuousOn φ.injective.injOn) hFZ hZF
  refine ⟨?_, ?_⟩
  · have : D \ (X ∩ Y) = (fun z => (φ.symm z : ℂ)) '' Zᶜ := by
      apply Subset.antisymm
      · rintro d ⟨hdD, hd⟩
        refine ⟨φ ⟨d, hdD⟩, fun h => hd ?_, by simp⟩
        exact ⟨(hmemX ⟨d, hdD⟩).1 h.1, (hmemY ⟨d, hdD⟩).1 h.2⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨(φ.symm z).2, fun h => hz ?_⟩
        rw [hZ₀, ← φ.apply_symm_apply z, mem_inter_iff, hmemX, hmemY]
        exact h
    rw [this]
    exact hpre.image _ (continuous_subtype_val.comp φ.symm.continuous).continuousOn
  · by_contra h
    rw [not_or] at h
    have hmiss : ∀ W : Set ℂ, W ⊆ D → W ≠ D → ∃ d : D, (d : ℂ) ∉ W := by
      intro W hW hne
      obtain ⟨d, hdD, hd⟩ := not_subset.1 fun hDW => hne (Subset.antisymm hW hDW)
      exact ⟨⟨d, hdD⟩, hd⟩
    obtain ⟨d, hd⟩ := hmiss X (hXY ▸ subset_union_left) h.1
    obtain ⟨e, he⟩ := hmiss Y (hXY ▸ subset_union_right) h.2
    obtain ⟨z, -, hzX, hzY⟩ := hpre X₀ᶜ Y₀ᶜ (hcl X hX).isOpen_compl (hcl Y hY).isOpen_compl
      (fun z hz => not_and_or.1 hz)
      ⟨φ d, fun hZd => hd ((hmemX d).1 hZd.1), fun hXd => hd ((hmemX d).1 hXd)⟩
      ⟨φ e, fun hZe => he ((hmemY e).1 hZe.2), fun hYe => he ((hmemY e).1 hYe)⟩
    exact (hcover z).elim hzX hzY

end MoT.Pf.S21_T1

#print axioms MoT.Pf.S21_T1.T1_totallyDisconnected
