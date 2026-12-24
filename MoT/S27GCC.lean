import MoT.S27GCB
import MoT.S34J1G
import MoT.S27GE
import MoT.Sec23Records

/-!
# Piece 27.G4, part C: the disks of two weldings into one chain

`Dat m φ F s v i h U G`: the jump `v` of the side `s` fills the component `U` of the bead `i`, whose field is `h`, with the chart `G`. Every component is
filled once by each welding (`Welding.dat`, `Dat.other`). For the second pair the closed disks lie in the filled forest since the gluing map is proper
(`Dat.fill`); so the size of its jump is at least the length of the boundary (`Dat.le_jump`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6 MoT.S34J1 QuantumZipper.CA

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F F' : (s : Side) → Forest γ s} {φ φ' : Side → Pos → Pos} {s s' : Side} {v v' : ℝ≥0} {i : ℕ}
  {h : HField} {U : Region} {G G' : SphereMap}

/-! ## The common contour -/

/-- The common contour of the two forests in the chain. -/
def cc (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) (t : ℝ≥0) : Pos := φ .left (contourPt γ bare (F .left) t)

theorem cc_side (W : Welding γ m F φ) (s : Side) (t : ℝ≥0) : φ s (contourPt γ bare (F s) t) = cc F φ t := by
  cases s
  · rfl
  · exact ((W.fibres (.left, _) (.right, _) (S27GE.mem_filled _ t) (S27GE.mem_filled _ t)).2 (.rel _ _ ⟨t, rfl, rfl⟩)).symm

theorem pts_form {r : RawChain HField} {P : Pos} (hP : P ∈ pts γ r (noForest γ)) :
    P.1 = 0 ∧ P.2.2 = (fun _ _ => pole) ∧ ∀ j, r j = none → P.2.1 j = pt 0 := by
  rcases hP with rfl | ((⟨j, z, hj, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, hG, -⟩) | ⟨s, G, v, z, hG, -⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, rfl, fun k hk => ?_⟩
    rw [beadPt_coord, ite_eq_right (fun e => by rw [e] at hk; rw [hk] at hj; exact absurd hj (by simp)), ite_eq_right (fun e => by rw [hk] at e; exact absurd e.1 (by simp))]
  · refine ⟨rfl, rfl, fun k hk => ?_⟩
    show (if (r k).isSome ∧ k ∈ S then pole else pt 0) = pt 0
    exact ite_eq_right (fun e => by rw [hk] at e; exact absurd e.1 (by simp))
  · exact absurd hG (by simp [noForest])
  · exact absurd hG (by simp [noForest])

theorem forget_none (hi : m i = none) : (forget m) i = none := by simp [forget, RawChain.map, hi]

/-- The common contour is a curve through the chain. -/
theorem run_of (W : Welding γ m F φ) (hg : ∀ s, IsGoodPath (F s).path) : Run γ m (cc F φ) := by
  have hmaps : ∀ t, cc F φ t ∈ pts γ (forget m) (noForest γ) := fun t => W.maps .left (S27GE.mem_filled _ t)
  have hch : ∀ i, ∃ θ : ℝ≥0 → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧ (∀ v, θ v ≤ 1) ∧ ((m i).isSome → ∃ v, θ v = 1) ∧
      (∀ v w, v < w → 0 < θ v → θ v < 1 → θ v < θ w) ∧ ∀ v, (cc F φ v).2.1 i = Rn m i (θ v) := by
    intro i
    cases hm : m i with
    | none =>
      refine ⟨fun _ => 0, continuous_const, monotone_const, rfl, fun _ => zero_le_one, fun h => absurd h (by simp), fun _ _ _ h => absurd h (lt_irrefl _),
        fun v => ?_⟩
      rw [(pts_form (hmaps v)).2.2 i (forget_none hm)]
      unfold Rn; rw [hm]; rfl
    | some q =>
      obtain ⟨l, g, k⟩ := q
      obtain ⟨θ, h1, h2, h3, ⟨w, h4⟩, h5, h6⟩ := W.chord i l g k hm
      refine ⟨fun v => min (θ v) 1, h1.min continuous_const, fun a b hab => min_le_min_right _ (h2 hab), by simp [h3], fun _ => min_le_right _ _,
        fun _ => ⟨w, by simp [h4]⟩, fun a b hab ha hb => ?_, fun v => ?_⟩
      · have ha' : 0 < θ a := (lt_min_iff.1 ha).1
        have hb' : θ a < 1 := by
          rcases min_lt_iff.1 hb with h | h
          · exact h
          · exact absurd h (lt_irrefl _)
        show min (θ a) 1 < min (θ b) 1
        rw [min_eq_left hb'.le]
        exact lt_min (h5 a b hab ha' hb') hb'
      · rw [Rn_some hm]
        refine (h6 v).trans ?_
        show (k 0).run (θ v) = (k 0).run (min (θ v) 1)
        rcases le_total (θ v) 1 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, Lib.N17_2Window.run_eq, Lib.N17_2Window.run_eq, projIcc_of_right_le _ h, projIcc_of_right_le _ le_rfl]
  refine ⟨hmaps, ?_, ?_, hch⟩
  · have h1 : ∀ t, cc F φ t = (0, (cc F φ t).2.1, fun _ _ => pole) := fun t => by
      obtain ⟨a, b, -⟩ := pts_form (hmaps t)
      rw [← a, ← b]
    rw [show cc F φ = fun t => (0, (cc F φ t).2.1, fun _ _ => pole) from funext h1]
    refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const)
    obtain ⟨θ, h2, -, -, -, -, -, h3⟩ := hch i
    rw [show (fun t => (cc F φ t).2.1 i) = fun t => Rn m i (θ t) from funext h3]
    exact (Rn_cont m i).comp h2
  · show φ .left _ = _
    rw [origin_eq' (hg .left), W.line .left 0 le_rfl]
    have : bankVec γ (forget m) .left 0 = fun _ => pt 0 := by
      funext j
      unfold bankVec
      split_ifs with h1 h2
      · rfl
      · exact absurd (by simp) h2
      · exact absurd (by simp) h2
      · rfl
    rw [this]; rfl

/-! ## The disks -/

structure Dat (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos) (F : (s : Side) → Forest γ s) (s : Side) (v : ℝ≥0) (i : ℕ) (h : HField) (U : Region)
    (G : SphereMap) : Prop where
  some : ∃ l k, m i = some (l, h, k) ∧ IsComp (half \ (k 0).trace) U
  jump : v ∈ jumps (F s).path
  ext : Extended G half U
  rep : ((F s).disk v).rep = chg γ hWin (localCoord G) h
  inner : ∀ z ∈ H, φ s (diskPt γ bare (F s) v (pt z)) = beadPt (forget m) i (G (pt z))

theorem comp_sub {A : Region} (hU : IsComp A U) : U ⊆ A ∧ U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨connectedComponentIn_subset _ _, z, mem_connectedComponentIn hz⟩

theorem Dat.sub (D : Dat m φ F s v i h U G) : U ⊆ half := by
  obtain ⟨l, k, -, h⟩ := D.some
  exact (comp_sub h).1.trans sdiff_subset

theorem Dat.isSome (D : Dat m φ F s v i h U G) : (m i).isSome := by
  obtain ⟨l, k, h, -⟩ := D.some
  rw [h]; rfl

theorem _root_.MoT.For.Welding.dat (W : Welding γ m F φ) (hv : v ∈ jumps (F s).path) : ∃ i h U G, Dat m φ F s v i h U G := by
  obtain ⟨i, l, h, k, hm, U, G, h1, h2, h3, h4⟩ := W.disks s v hv
  exact ⟨i, h, U, G, ⟨l, k, hm, h1⟩, hv, h2, h3, h4⟩

theorem half_ne {w : Sph} (hw : w ∈ half) : w ≠ pt 0 ∧ w ≠ pole := by
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨fun e => ?_, OnePoint.coe_ne_infty z⟩
  have e1 : z = 0 := OnePoint.coe_injective e
  have e2 : 0 < z.im := hz
  rw [e1] at e2; simp at e2

/-- The same component is filled by the other welding too. -/
theorem Dat.other (D : Dat m φ F s v i h U G) (W' : Welding γ m F' φ') : ∃ s' v' G', Dat m φ' F' s' v' i h U G' := by
  obtain ⟨l, k, hm, hU⟩ := D.some
  obtain ⟨⟨s', v'⟩, ⟨hv', himg⟩, -⟩ := W'.once i l h k hm U hU
  obtain ⟨i2, h2, U2, G2, D2⟩ := W'.dat hv'
  have himg : (fun z => φ' s' (diskPt γ bare (F' s') v' (pt z))) '' H = beadPt (forget m) i '' U := himg
  have h1 : beadPt (forget m) i2 '' U2 = beadPt (forget m) i '' U := by
    rw [← himg, ← D2.ext.1.2.2.1.image_eq, half, image_image, image_image]
    exact image_congr fun z hz => (D2.inner z hz).symm
  obtain ⟨l2, k2, hm2, hU2⟩ := D2.some
  obtain ⟨w, hw⟩ := (comp_sub hU2).2
  have hi : i2 = i := by
    by_contra hne
    obtain ⟨w', -, he⟩ := h1 ▸ mem_image_of_mem (beadPt (forget m) i2) hw
    have h3 := beadPt_self (forget m) i2 w
    rw [← he] at h3
    have h4 := half_ne (D2.sub hw)
    rcases beadPt_ends (forget m) hne w' with h5 | h5
    · exact h4.1 (h3.symm.trans h5)
    · exact h4.2 (h3.symm.trans h5)
  subst hi
  have hUU : U2 = U := (image_injective.2 fun _ _ => beadPt_inj) h1
  subst hUU
  rw [hm] at hm2
  obtain ⟨-, rfl, -⟩ : l = l2 ∧ h = h2 ∧ k = k2 := by simpa using hm2
  exact ⟨s', v', G2, D2⟩

theorem half_clos {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half := subset_closure (mem_image_of_mem pt hz)

/-- The gluing map on a closed disk which lies in the filled forest. -/
theorem Dat.read (D : Dat m φ F s v i h U G) (W : Welding γ m F φ) (hf : closedDisk (F s) v ⊆ filled (F s)) {w : Sph} (hw : w ∈ closure half) :
    φ s (diskPt γ bare (F s) v w) = beadPt (forget m) i (G w) := by
  have h1 : EqOn (fun w => φ s (diskPt γ bare (F s) v w)) (fun w => beadPt (forget m) i (G w)) half := by
    rintro _ ⟨z, hz, rfl⟩; exact D.inner z hz
  exact h1.of_subset_closure ((W.cont s).comp (diskPt_cont (F s) v).continuousOn fun w hw => hf (mem_image_of_mem _ hw))
    ((beadPt_cont (forget m) i).comp_continuousOn D.ext.2) subset_closure subset_rfl hw

/-- **The closed disks of the second pair lie in its filled forests**, since its gluing map is proper. -/
theorem Dat.fill (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') (W : Welding γ m F φ) (W' : Welding γ m F' φ')
    (hf : closedDisk (F s) v ⊆ filled (F s)) : closedDisk (F' s') v' ⊆ filled (F' s') := by
  set K : Set Pos := beadPt (forget m) i '' (G '' closure half) with hK
  have hKc : IsCompact K := (isClosed_closure.isCompact.image_of_continuousOn D.ext.2).image (beadPt_cont _ i)
  have hKs : K ⊆ pts γ (forget m) (noForest γ) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [← D.read W hf hw]
    exact W.maps s (hf (mem_image_of_mem _ hw))
  have h1 : IsClosed (filled (F' s') ∩ φ' s' ⁻¹' K) := (W'.proper s' K hKs hKc).isClosed
  have h2 : diskPt γ bare (F' s') v' '' half ⊆ filled (F' s') ∩ φ' s' ⁻¹' K := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Or.inr (Or.inr ⟨s', F' s', v', z, by simp [only], D'.jump, hz, rfl⟩), ?_⟩
    rw [mem_preimage, D'.inner z hz]
    have h3 : G' (pt z) ∈ U := D'.ext.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
    rw [← D.ext.1.2.2.1.image_eq] at h3
    exact mem_image_of_mem _ (image_mono subset_closure h3)
  exact (image_closure_subset_closure_image (diskPt_cont (F' s') v')).trans ((h1.closure_subset_iff.2 h2).trans inter_subset_left)

/-- The two charts differ by a real Möbius map. -/
theorem Dat.mob (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') : ∃ p q r t : ℝ, 0 < p * t - q * r ∧
    EqOn (localCoord G') (localCoord G ∘ realMobius p q r t) H ∧ (∀ z ∈ H, G (pt z) = pt (localCoord G z)) ∧ (∀ z ∈ H, G' (pt z) = pt (localCoord G' z)) ∧
    ((F' s').disk v').rep = chg γ hWin (realMobius p q r t) ((F s).disk v).rep := by
  have hU : U = pt '' (pt ⁻¹' U) := by
    rw [image_preimage_eq_inter_range]
    refine (inter_eq_left.2 fun w hw => ?_).symm
    obtain ⟨z, -, rfl⟩ := D.sub hw
    exact mem_range_self z
  have hU' : pt ⁻¹' U ⊆ H := fun z hz => by
    obtain ⟨z', hz', he⟩ := D.sub hz
    have e : z' = z := OnePoint.coe_injective he
    rwa [← e]
  obtain ⟨c1, e1⟩ := chart_local (by rw [← hU]; exact D.ext)
  obtain ⟨c2, e2⟩ := chart_local (by rw [← hU]; exact D'.ext)
  obtain ⟨p, q, r, t, hdet, hE⟩ := mob_between c1 c2
  exact ⟨p, q, r, t, hdet, hE, e1, e2, by rw [D'.rep, D.rep, chg_eqOn hE, ← chg_comp γ (c1.conf hU') (conf_mob hdet)]⟩

theorem loop_mob (hγ : γ ∈ Ioo 0 2) {f : HField} {J p q r t : ℝ} (hf : Full2 γ f) (hL : Loop (rootLen γ f) J) (hdet : 0 < p * t - q * r) :
    Loop (rootLen γ (chg γ hWin (realMobius p q r t) f)) J := by
  refine ⟨hL.pos, ?_, ((hf.chart hγ hdet).nice hγ).diffuse⟩
  rw [(hf.nice hγ).rule p q r t hdet, Measure.map_apply (lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ, hL.mass]

/-- **The size of the jump is at least the length of the boundary of its disk**, if the closed disk lies in the filled forest. -/
theorem le_jump {F : Forest γ s} (hx : IsGoodPath F.path) (hv : v ∈ jumps F.path) {J : ℝ} (hL : Loop (rootLen γ (F.disk v).rep) J)
    (hf : closedDisk F v ⊆ filled F) : J ≤ Lev.jump F.path v := by
  by_contra! hlt
  have hv0 : 0 < Lev.jump F.path v := hv
  set c0 := (Lev.jump F.path v + J) / 2 with hc0
  obtain ⟨x, hx0⟩ := hL.exists_cdf (v := c0) ⟨by rw [hc0]; linarith, by rw [hc0]; linarith⟩
  have h1 : diskPt γ bare F v (realPt x) ∈ filled F := hf (mem_image_of_mem _ (line_mem_closure (Or.inr (mem_range_self x))))
  have hk : ∀ w, (diskPt γ bare F v w).2.2 s v = w := fun w => by rw [diskPt_eq]; simp
  -- a contour coordinate is not this point
  have key : ∀ t, F.onCircle v (height F.path v t) ≠ realPt x := fun t he => by
    unfold Forest.onCircle at he
    have hm := sel_mem (s := s) (height_mem hx v t)
    rw [ite_eq_left hv, bdryPt_eq, ← hL.bp_cdf x, hL.bp_eq ⟨hm.1, hm.2.trans hlt.le⟩ (Ioo_subset_Icc_self (hL.cdf_mem x)),
      cd_zero ⟨hm.1, hm.2.trans hlt.le⟩ (Ioo_subset_Icc_self (hL.cdf_mem x)), hx0] at he
    have := hm.2
    rcases he with he | ⟨-, he⟩ | ⟨-, he⟩ <;> rw [hc0] at he <;> linarith
  have hkey := hk (realPt x)
  rcases h1 with h1 | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨e, G, t, hG, h1⟩) | ⟨e, G, w, z, hG, hw, hz, h1⟩
  · rw [h1] at hkey; exact realPt_ne x hkey.symm
  · exact absurd hi (by simp [bare])
  · obtain ⟨i, hi, -⟩ := hS.2
    exact absurd hi (by simp [bare])
  · by_cases h : e = s
    · subst h
      have : F = G := by simpa [only] using hG
      subst this
      rw [h1, contourPt_eq] at hkey
      have h2 : F.vec t v = realPt x := by simpa using hkey
      exact key t h2
    · simp [only, noForest, Function.update_of_ne h] at hG
  · by_cases h : e = s
    · subst h
      have : F = G := by simpa [only] using hG
      subst this
      rw [h1, diskPt_eq] at hkey
      by_cases hvw : v = w
      · subst hvw
        have h2 : pt z = realPt x := by simpa using hkey
        have h3 : z = x := OnePoint.coe_injective h2
        rw [h3] at hz; simp at hz
      · have h2 : F.vec w v = realPt x := by simpa [Function.update_of_ne hvw] using hkey
        exact key w h2
    · simp [only, noForest, Function.update_of_ne h] at hG

theorem onCircle_clos (F : Forest γ s) (v : ℝ≥0) (u : ℝ) : F.onCircle v u ∈ closure half := by
  refine line_mem_closure ?_
  unfold Forest.onCircle bdryPt
  split_ifs
  · exact Or.inr (mem_range_self _)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The circle of a jump as a `Cell`. -/
theorem Dat.cell (D : Dat m φ F s v i h U G) (W : Welding γ m F φ) (hx : IsGoodPath (F s).path) (hf : closedDisk (F s) v ⊆ filled (F s)) {J : ℝ}
    (hL : Loop (rootLen γ ((F s).disk v).rep) J) : Cell m (cc F φ) (F s) v i G J :=
  ⟨D.isSome, D.jump, hx, hL, le_jump hx D.jump hL hf, fun u hu => by
    rw [← cc_side W s, ← diskPt_circle' hx D.jump hu, D.read W hf (onCircle_clos _ _ _)]⟩

/-! ## The charts at the boundary -/

theorem line_nhds (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; simp

theorem tend_line {G : SphereMap} (hG : ContinuousOn G (closure half)) (x : ℝ) : Tendsto (fun z : ℂ => G (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (G (realPt x))) := by
  have h1 : ContinuousWithinAt G (closure half) (realPt x) := hG _ (line_mem_closure (Or.inr (mem_range_self x)))
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz using half_clos hz

/-- At a boundary point the second chart is the first one after the Möbius map. -/
theorem mob_line {p q r t : ℝ} (hdet : 0 < p * t - q * r) (hG : ContinuousOn G (closure half)) (hG' : ContinuousOn G' (closure half))
    (hE : ∀ z ∈ H, G' (pt z) = G (pt (realMobius p q r t z))) {x : ℝ} (hx : r * x + t ≠ 0) : G' (realPt x) = G (realPt (lineMob p q r t x)) := by
  have := line_nhds x
  have h1 : Tendsto (realMobius p q r t) (𝓝[H] (x : ℂ)) (𝓝[H] ((lineMob p q r t x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : ((r : ℂ) * (x : ℂ) + t) ≠ 0 := by exact_mod_cast hx
      have h2 : ContinuousAt (realMobius p q r t) (x : ℂ) := by
        unfold realMobius
        exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
      have h3 : realMobius p q r t (x : ℂ) = ((lineMob p q r t x : ℝ) : ℂ) := by unfold realMobius lineMob; push_cast; rfl
      rw [← h3]
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using realMobius_mem_H hdet hz
  refine tendsto_nhds_unique (tend_line hG' x) (((tend_line hG _).comp h1).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (hE z hz).symm

end MoT.S27GC
