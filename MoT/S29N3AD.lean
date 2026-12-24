import MoT.S29N3AC
import MoT.S33J1D

/-!
# Piece 29.N3a, part D: the sweep of a disk of the welding, and its disconnection (deterministic)

`nice_of`: the disk of the jump `v` in the welding is a circle disk of the chord on the side of the forest, with the sweep of 29.N3a: the boundary point `y`
is visited at the passage time of its height on the circle, in the order of the circle, and the disk is disconnected at the last visit `τ_v(0)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-! ## Components -/

/-- An open component of a larger set whose boundary points are not in the smaller one. -/
theorem comp_of_boundary {X : Type} [TopologicalSpace X] {A B V : Set X} (hV : IsComp A V) (ho : IsOpen V) (hAB : A ⊆ B)
    (hb : ∀ q ∈ closure V, q ∉ V → q ∉ B) : IsComp B V := by
  obtain ⟨z, hz, e⟩ := hV
  have hzV : z ∈ V := e ▸ mem_connectedComponentIn hz
  have hVB : V ⊆ B := e ▸ (connectedComponentIn_subset _ _).trans hAB
  have hVc : IsPreconnected V := e ▸ isPreconnected_connectedComponentIn
  refine ⟨z, hAB hz, Subset.antisymm (hVc.subset_connectedComponentIn hzV hVB) ?_⟩
  refine (isPreconnected_connectedComponentIn (F := B) (x := z)).subset_left_of_subset_union ho (isClosed_closure (s := V)).isOpen_compl
    (Set.disjoint_left.2 fun q h1 h2 => h2 (subset_closure h1)) (fun q hq => ?_) ⟨z, mem_connectedComponentIn (hAB hz), hzV⟩
  by_cases h : q ∈ V
  · exact .inl h
  · exact .inr fun h2 => hb q h2 h (connectedComponentIn_subset _ _ hq)

/-- A component contains its boundary points in the set. -/
theorem comp_closed {X : Type} [TopologicalSpace X] {B V : Set X} (hV : IsComp B V) {q : X} (hq : q ∈ closure V) (hB : q ∈ B) : q ∈ V := by
  obtain ⟨z, hz, e⟩ := hV
  have hzV : z ∈ V := e ▸ mem_connectedComponentIn hz
  have hVB : V ⊆ B := e ▸ connectedComponentIn_subset _ _
  have hVc : IsPreconnected V := e ▸ isPreconnected_connectedComponentIn
  have h1 : IsPreconnected (insert q V) := hVc.subset_closure (subset_insert _ _) (insert_subset hq subset_closure)
  rw [e]
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hzV) (insert_subset hB hVB) (mem_insert _ _)

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}
  {U : Set ℂ} {s : Side} {v : ℝ≥0} {G : SphereMap}

variable (S : Pre γ x t N d φ)
include S

/-- Good points soon after a given point. -/
theorem soon (hv : v ∈ Lev.jumps (forestOf γ x s).path) {Q : ℝ → Prop} (hQ : ∀ᵐ y ∂rootLen γ ((forestOf γ x s).disk v).rep, Q y) (y : ℝ) {ε : ℝ} (hε : 0 < ε)
    {T : ℝ≥0} (hT : t (tau γ x s v y) < T) : ∃ y', along s y < along s y' ∧ along s y' < along s y + ε ∧ t (tau γ x s v y') < T ∧ Q y' := by
  have hz := zed_mem S hv y
  obtain ⟨w, hw⟩ := S34J1.along_surj s (along s y + ε)
  have hyw := zed_lt S hv (show along s y < along s w by rw [hw]; linarith)
  have hT' : tau γ x s v y < N T := by have := S.mono hT; rwa [S.left] at this
  obtain ⟨u', hu', hu2⟩ := circle_near (S.core s) hv ⟨by linarith [hz.2], by linarith [hz.1]⟩ hT'
  have hw' := zed_mem S hv w
  obtain ⟨y', hy', hy2⟩ := pick (e := s) (S.nice s v hv) (a := zed γ x s v y) (c := min (zed γ x s v w) (Lev.jump (forestOf γ x s).path v - u'))
    (lt_min hyw (by linarith [hu'.2])) hz.1.le ((min_le_left _ _).trans (by rw [S.per s v hv]; exact hw'.2.le)) hQ
  have h1 : zed γ x s v y < zed γ x s v y' := hy'.1
  have h2 : zed γ x s v y' < zed γ x s v w := hy'.2.trans_le (min_le_left _ _)
  have h3 : zed γ x s v y' < Lev.jump (forestOf γ x s).path v - u' := hy'.2.trans_le (min_le_right _ _)
  refine ⟨y', (zed_lt_iff S hv).1 h1, hw ▸ (zed_lt_iff S hv).1 h2, ?_, hy2⟩
  have h4 : tau γ x s v y' < Lev.circleTime (forestOf γ x s).path v u' :=
    circle_anti (S.core s) hv ⟨hu'.1.le, by linarith [hu'.2, hz.1]⟩ ⟨by linarith [hu'.1], by linarith [(zed_mem S hv y').1]⟩ (by linarith)
  have h5 := S.glue.time.mono (h4.trans hu2)
  rwa [S.right] at h5

/-- **The chord runs along the boundary.** -/
theorem swept (I : Idx γ x d φ (pt '' U) s v n l g b G) (hU : IsRegion (pt '' U)) (y : ℝ) :
    ((d.piece n).F ∘ G) (realPt y) = pt ((capOf x.2).η (t (tau γ x s v y))) := by
  have hv := I.jump
  have key : ∀ k : ℕ, ∃ y', along s y < along s y' ∧ along s y' < along s y + 1 / ((k : ℝ) + 1) ∧
      t (tau γ x s v y') < t (tau γ x s v y) + 1 / ((k : ℝ≥0) + 1) ∧ Fine γ x s v G y' := fun k =>
    soon S hv (good_ae S I) y (by positivity) (lt_add_of_pos_right _ (by positivity))
  choose y' h1 h2 h3 h4 using key
  have hal : ∀ w w' : ℝ, |w' - w| = |along s w' - along s w| := fun w w' => by
    cases s
    · simp only [along_left]
    · simp only [along_right]; rw [← abs_neg]; congr 1; ring
  have l1 : Tendsto y' atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, hal, abs_of_pos (sub_pos.2 (h1 k))]
    linarith [h2 k]
  have l2 : Tendsto (fun k => t (tau γ x s v (y' k))) atTop (𝓝 (t (tau γ x s v y))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun k : ℕ => t (tau γ x s v y) + 1 / ((k : ℝ≥0) + 1)) tendsto_const_nhds ?_
      (fun k => (S.glue.time.mono (tau_lt S hv (h1 k))).le) fun k => (h3 k).le
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (t (tau γ x s v y))
  have c1 : Tendsto (fun k => ((d.piece n).F ∘ G) (realPt (y' k))) atTop (𝓝 (((d.piece n).F ∘ G) (realPt y))) :=
    ((I.extended S.glue hU).2 _ (N9_8.realPt_mem_closure_half y)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(N8_1Fin.continuous_realPt.tendsto y).comp l1, Eventually.of_forall fun _ => N9_8.realPt_mem_closure_half _⟩)
  have c2 : Tendsto (fun k => pt ((capOf x.2).η (t (tau γ x s v (y' k))))) atTop (𝓝 (pt ((capOf x.2).η (t (tau γ x s v y))))) :=
    ((OnePoint.continuous_coe.comp S.cont).tendsto _).comp l2
  exact tendsto_nhds_unique c1 (c2.congr fun k => (good_run S I (h4 k)).symm)

/-- The last visit. -/
theorem last_lub (hv : v ∈ Lev.jumps (forestOf γ x s).path) :
    (∀ y, tau γ x s v y < Lev.circleTime (forestOf γ x s).path v 0) ∧
      ∀ B, (∀ y, tau γ x s v y ≤ B) → Lev.circleTime (forestOf γ x s).path v 0 ≤ B := by
  have hj : 0 < Lev.jump (forestOf γ x s).path v := hv
  refine ⟨fun y => ?_, fun B hB => circle_end (forest_path γ x s) (S.core s) hv (S.root s v hv) fun u hu => ?_⟩
  · have hz := zed_mem S hv y
    exact circle_anti (S.core s) hv ⟨le_rfl, hj.le⟩ ⟨by linarith [hz.2], by linarith [hz.1]⟩ (by linarith [hz.2])
  · obtain ⟨y, hy, -⟩ := pick (e := s) (S.nice s v hv) (a := Lev.jump (forestOf γ x s).path v - u) (c := Lev.jump (forestOf γ x s).path v) (Q := fun _ => True)
      (by linarith [hu.1]) (by linarith [hu.2]) (S.per s v hv).ge (Eventually.of_forall fun _ => trivial)
    have hy1 : Lev.jump (forestOf γ x s).path v - u < zed γ x s v y := hy.1
    have hz := zed_mem S hv y
    exact (circle_anti (S.core s) hv ⟨by linarith [hz.2], by linarith [hz.1]⟩ ⟨hu.1.le, hu.2.le⟩ (by linarith)).le.trans (hB y)

/-- The root of the disk is the point of the last visit. -/
theorem root_run (I : Idx γ x d φ (pt '' U) s v n l g b G) (hU : IsRegion (pt '' U)) :
    ((d.piece n).F ∘ G) pole = pt ((capOf x.2).η (t (Lev.circleTime (forestOf γ x s).path v 0))) := by
  have hv := I.jump
  obtain ⟨k1, k2⟩ := last_lub S hv
  set f : ℝ → ℝ≥0 := fun a => tau γ x s v (-s.sign * a) with hf
  have hal : ∀ a, along s (-s.sign * a) = a := fun a => by cases s <;> simp [along, Side.sign]
  have hm : Monotone f := fun a a' h => by
    rcases h.lt_or_eq with h | h
    · exact (tau_lt S hv (by rw [hal, hal]; exact h)).le
    · rw [h]
  have hlub : IsLUB (range f) (Lev.circleTime (forestOf γ x s).path v 0) := by
    refine ⟨?_, fun B hB => k2 B fun y => ?_⟩
    · rintro _ ⟨a, rfl⟩; exact (k1 _).le
    · have : y = -s.sign * along s y := by cases s <;> simp [along, Side.sign]
      rw [this]; exact hB ⟨along s y, rfl⟩
  have l1 := tendsto_atTop_isLUB hm hlub
  have c2 : Tendsto (fun a => pt ((capOf x.2).η (t (f a)))) atTop (𝓝 (pt ((capOf x.2).η (t (Lev.circleTime (forestOf γ x s).path v 0))))) :=
    ((OnePoint.continuous_coe.comp (S.cont.comp S.glue.time.cont)).tendsto _).comp l1
  have c1 : Tendsto (fun a : ℝ => ((d.piece n).F ∘ G) (realPt (-s.sign * a))) atTop (𝓝 (((d.piece n).F ∘ G) pole)) := by
    have h1 := S16C5.bank_top s.opp
    have h2 : (fun a : ℝ => realPt (s.opp.sign * a)) = fun a => realPt (-s.sign * a) := by funext a; cases s <;> simp [Side.opp, Side.sign]
    rw [h2] at h1
    exact ((I.extended S.glue hU).2 pole N17_2Chart.pole_mem).tendsto.comp h1
  exact tendsto_nhds_unique c1 (c2.congr fun a => (swept S I hU _).symm)

/-- **Disconnection.** The disk is disconnected from `∞` at the last visit. -/
theorem close_at (I : Idx γ x d φ (pt '' U) s v n l g b G) (hU : IsRegion (pt '' U)) (hC : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) :
    closeCap (capOf x.2) U = t (Lev.circleTime (forestOf γ x s).path v 0) := by
  have hv := I.jump
  obtain ⟨k1, k2⟩ := last_lub S hv
  have hE := I.extended S.glue hU
  have ho : IsOpen U := by
    have := hU.1.preimage OnePoint.continuous_coe
    rwa [show ((↑) : ℂ → Sph) ⁻¹' (pt '' U) = U from preimage_image_eq _ OnePoint.coe_injective] at this
  have hcl : ∀ q ∈ closure U, pt q ∈ closure (pt '' U) := fun q hq =>
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hq)
  set T := t (Lev.circleTime (forestOf γ x s).path v 0) with hT
  have mem : IsComp (IGBlueprint.H \ (capOf x.2).track T) U := by
    refine comp_of_boundary hC ho (sdiff_subset_sdiff_right (by rintro _ ⟨q, -, rfl⟩; exact ⟨q, rfl⟩)) fun q hq hqU hqB => hqB.2 ?_
    obtain ⟨p, hp, rfl | ⟨y, rfl⟩⟩ := N77_3Fin.over_real hE (a := pt q) ⟨hcl q hq, fun ⟨w, hw, e⟩ => hqU (pt_inj e ▸ hw)⟩
    · rw [root_run S I hU] at hp
      exact ⟨T, ⟨zero_le, le_rfl⟩, pt_inj hp⟩
    · rw [swept S I hU] at hp
      exact ⟨_, ⟨zero_le, (S.glue.time.mono (k1 y)).le⟩, pt_inj hp⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) mem) (le_csInf ⟨T, mem⟩ fun q hq => ?_)
  by_contra hlt
  have hlt := not_le.1 hlt
  -- a good point after `q`
  obtain ⟨y₀, hy₀⟩ : ∃ y, N q < tau γ x s v y := by
    by_contra hno
    push Not at hno
    have h1 := S.glue.time.mono.monotone (k2 _ hno)
    rw [S.right] at h1; exact not_lt.2 h1 hlt
  obtain ⟨y, hy, -, -, hyF⟩ := soon S hv (good_ae S I) y₀ one_pos (lt_add_one (t (tau γ x s v y₀)))
  have hqy : q < t (tau γ x s v y) := by
    have := S.glue.time.mono (hy₀.trans (tau_lt S hv hy)); rwa [S.right] at this
  have hon := good_once S I hyF
  have h2 : pt ((capOf x.2).η (t (tau γ x s v y))) ∈ closure (pt '' U) := by
    rw [← swept S I hU y, N77_3Fin.closure_eq hE]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half y)
  have h3 := comp_closed hq (S33P4.closure_plane h2) ⟨hon.1, by rintro ⟨w, hw, e⟩; exact not_lt.2 (hon.2 w e ▸ hw.2) hqy⟩
  obtain ⟨z, -, e⟩ := hC
  exact (connectedComponentIn_subset _ _ (e ▸ h3)).2 ⟨_, rfl⟩

/-- The field of the disk is the field of the forest. -/
theorem field_eq (I : Idx γ x d φ (pt '' U) s v n l g b G) :
    bubbleField γ x.1 (sweepOf γ x t d s v n G) = ((forestOf γ x s).disk v).rep := by
  obtain ⟨hp, hg⟩ := S.glue.piece I.bead
  have hpH : (d.piece n).U ⊆ half := piece_closed hp
  have loc : ∀ {F : SphereMap} {V : Region}, Extended F half V → V ⊆ half → Conf (localCoord F) hWin hWin ∧ ∀ z ∈ IGBlueprint.H, F (pt z) = pt (localCoord F z) := by
    intro F V hF hV
    have e : pt '' (pt ⁻¹' V) = V := image_preimage_eq_of_subset fun q hq => by obtain ⟨z, -, rfl⟩ := hV hq; exact ⟨z, rfl⟩
    rw [← e] at hF
    obtain ⟨h1, h2⟩ := S34J1.chart_local hF
    refine ⟨h1.conf fun z hz => ?_, h2⟩
    obtain ⟨w, hw, e'⟩ := hV hz
    exact pt_inj e' ▸ hw
  obtain ⟨c1, -⟩ := loc (hp.2 .left).1.1 hpH
  obtain ⟨c2, e2⟩ := loc I.chart inter_subset_left
  rw [I.rep, hg, chg_comp γ c1 c2]
  have e : EqOn (localCoord (sweepOf γ x t d s v n G).F) (localCoord (d.piece n).F ∘ localCoord G) (points hWin) := fun z hz => by
    have h1 := e2 z hz
    simp only [sweepOf, localCoord, Function.comp_apply] at h1 ⊢
    rw [← h1]
  exact Lib.N21_2Fin.pullAdd_congr_window x.1 e fun z hz => by simp only [corr, e.deriv hWin.isOpen hz]

/-- **The disk of `v` has the sweep of 29.N3a.** -/
theorem nice_of (I : Idx γ x d φ (pt '' U) s v n l g b G) (hC : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) :
    S33J1.Nice γ x N s v U (sweepOf γ x t d s v n G) := by
  have hv := I.jump
  have hU : IsRegion (pt '' U) := N19_1Rep.comp_region (S33P4.comp_sphere S.glue.drives hC)
  have hc := close_at S I hU hC
  obtain ⟨k1, k2⟩ := last_lub S hv
  have hf := field_eq S I
  refine ⟨hv, ⟨hC, I.extended S.glue hU, bot_lt_top, fun y y' _ h => S.glue.time.mono (tau_lt S hv h), fun y _ => swept S I hU y,
    fun y h => absurd h not_lt_bot, ?_, ?_⟩, rfl, by rw [hc, S.left], ?_, by rw [hf]; exact S.per s v hv, ?_⟩
  · rw [hc]; exact root_run S I hU
  · rw [hc]
    refine ⟨?_, fun B hB => ?_⟩
    · rintro _ ⟨y, -, rfl⟩; exact (S.glue.time.mono (k1 y)).le
    · have h1 : Lev.circleTime (forestOf γ x s).path v 0 ≤ N B := k2 _ fun y => by
        have h2 : t (tau γ x s v y) ≤ B := hB ⟨y, EReal.bot_lt_coe _, rfl⟩
        have := S.mono.monotone h2; rwa [S.left] at this
      have := S.glue.time.mono.monotone h1
      rwa [S.right] at this
  · rw [hf]; exact Quot.out_eq _
  · rw [hf]
    filter_upwards [good_ae S I] with y hy
    exact ⟨good_once S I hy, S.left _⟩

end MoT.S29N3A
