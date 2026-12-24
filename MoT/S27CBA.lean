import IGBlueprint.Lib.N36_3Pair
import MoT.S25FL4A
import MoT.S26FA
import MoT.S26DU
import MoT.S25JC

/-!
# 27.C2, part A: the timed disk of a gap, seen in the closed bead

Deterministic. `β` is the curve in the closed bead (`Sk25.BeadPath`), `V` a component of the chord with the filling interval `[A, B]`, `φ` its closed
chart. The plane component of the interval, the interior of `η [A, B]`, is the plane image of `V` (`inside_eq`); so the timed disk `q` of the interval
is the curve `β` in the chart `φ ∘ S`, `S` an automorphism of the half-plane (`disk_lift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S27CB

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26

/-! ## Charts -/

/-- A chart of a region of the half-plane, after a chart of a plane domain. -/
theorem ext_comp {f g : SphereMap} {D V : Region} (hf : Extended f half D) (hD : pole ∉ D) (hg : Extended g half V) (hV : V ⊆ half) :
    Extended (f ∘ g) half (f '' V) := by
  obtain ⟨hi, ho⟩ := S25FL4.plane_open hf hD hV hg.1.2.1.1
  have hb := hg.1.2.2.1
  have hcl : MapsTo g (closure half) (closure half) := fun p hp =>
    closure_mono (hb.mapsTo.image_subset.trans hV) (hg.2.image_closure ⟨p, hp, rfl⟩)
  have hc : ContinuousOn (f ∘ g) (closure half) := hf.2.comp hg.2 hcl
  refine ⟨⟨hg.1.1, ⟨ho, hg.1.2.1.2.image f (hf.2.mono (hV.trans subset_closure))⟩, (hi.bijOn_image).comp hb, hc.mono subset_closure, ?_⟩, hc⟩
  rintro z hz hne
  have hzV := hb.mapsTo hz
  obtain ⟨w, hw, e⟩ := hV hzV
  have hgz : g (pt z) ≠ pole := fun h => OnePoint.coe_ne_infty w (e.trans h)
  have hgd := hg.1.2.2.2.2 z hz hgz
  have e1 : localCoord g z = w := by show value (g (pt z)) = w; rw [← e]; rfl
  have hfd : DifferentiableAt ℂ (localCoord f) (localCoord g z) := by
    rw [e1]
    refine hf.1.2.2.2.2 w ⟨w, hw, rfl⟩ fun h => hD ?_
    rw [← h]; exact hf.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  refine (hfd.comp z hgd).congr_of_eventuallyEq ?_
  obtain ⟨z', hz', hzz⟩ := hz
  obtain rfl : z' = z := OnePoint.coe_injective hzz
  filter_upwards [hWin.isOpen.mem_nhds hz'] with y hy
  obtain ⟨v, -, e2⟩ := hV (hb.mapsTo ⟨y, hy, rfl⟩)
  show value (f (g (pt y))) = value (f (pt (value (g (pt y)))))
  rw [← e2]; rfl

/-- An automorphism of the sphere which is a real Möbius map on the half-plane. -/
structure Auto (S : Sph ≃ₜ Sph) (m : ℂ → ℂ) : Prop where
  conf : Conf m hWin hWin
  bij : BijOn m IGBlueprint.H IGBlueprint.H
  eq : ∀ z ∈ IGBlueprint.H, S (pt z) = pt (m z)

theorem Auto.img {S : Sph ≃ₜ Sph} {m : ℂ → ℂ} (H : Auto S m) : S '' half = half := by
  show S '' (pt '' IGBlueprint.H) = pt '' IGBlueprint.H
  rw [image_image, image_congr (fun z hz => H.eq z hz), ← image_image pt m, H.bij.image_eq]

theorem Auto.img_cl {S : Sph ≃ₜ Sph} {m : ℂ → ℂ} (H : Auto S m) : S '' closure half = closure half := by
  rw [S.image_closure, H.img]

theorem Auto.comp {S T : Sph ≃ₜ Sph} {m n : ℂ → ℂ} (H : Auto S m) (H' : Auto T n) : Auto (S.trans T) (n ∘ m) :=
  ⟨H'.conf.comp H.conf, H'.bij.comp H.bij, fun z hz => by
    show T (S (pt z)) = _
    rw [H.eq z hz, H'.eq _ (H.bij.mapsTo hz)]; rfl⟩

theorem Auto.ext {S : Sph ≃ₜ Sph} {m : ℂ → ℂ} (H : Auto S m) {g : SphereMap} {V : Region} (hg : Extended g half V) : Extended (g ∘ S) half V := by
  refine HydroBdry.extended_comp hg H.img HydroBdry.isRegion_half' fun z hz => ?_
  obtain ⟨z', hz', e⟩ := hz
  obtain rfl : z' = z := OnePoint.coe_injective e
  refine ⟨m z', H.eq _ hz', ?_⟩
  refine (H.conf.diff.differentiableAt (hWin.isOpen.mem_nhds hz')).congr_of_eventuallyEq ?_
  filter_upwards [hWin.isOpen.mem_nhds hz'] with y hy
  show value (S (pt y)) = m y
  rw [H.eq y hy]; rfl

/-- The local form of a chart after an automorphism. -/
theorem Auto.local {S : Sph ≃ₜ Sph} {m : ℂ → ℂ} (H : Auto S m) (g : SphereMap) : EqOn (localCoord (g ∘ S)) (localCoord g ∘ m) IGBlueprint.H :=
  fun z hz => by show value (g (S (pt z))) = value (g (pt (m z))); rw [H.eq z hz]

/-- A coordinate change depends on the values on the half-plane only, for a field on any domain. -/
theorem chg_congr {γ : ℝ} {U : Window} {f g : ℂ → ℂ} (hfg : EqOn f g (points hWin)) (h : Fld U) : chg γ hWin f h = chg γ hWin g h := by
  have hd := hfg.deriv hWin.isOpen
  exact N21_2Fin.pullAdd_congr_window h hfg fun z hz => by simp only [corr, hd hz]

/-! ## The plane component -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a A B : ℝ} {D V : Region} {p : Dec hWin 1} {F φ : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph} {q : TDisk}

/-- The interior of `η [a + A, a + B]` is the plane image of the component. -/
theorem inside_eq {μ : Measure ℂ} (hμ : MeasureTime μ c) (hc : Continuous c.η) (H : BeadPath γ h c a D p F o e β) (ho : IsOpen V)
    (hs : V ⊆ half) (hAB : A < B) (hoA : (o : ℝ) ≤ A) (hBe : B ≤ e) (himg : β '' Icc A B = closure V)
    (hout : ∀ y ∈ frontier (F '' V), ∃ u, B ≤ u ∧ pt (c.η (a + u)) = y) :
    onSphere (win (c.interval (a + A) (a + B))) = F '' V := by
  have hF : Extended F half D := H.chart.1
  have hop := (S25FL4.plane_open hF (S25J.pole_notMem H) hs ho).2
  have hl : ∀ u ∈ Icc A B, F (β u) = pt (c.η (a + u)) := fun u hu => H.lift u ⟨hoA.trans hu.1, hu.2.trans hBe⟩
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ interior (c.interval (a + A) (a + B)) := hw
    obtain ⟨t, ht, rfl⟩ := interior_subset hw'
    by_contra hn
    have hu : t - a ∈ Icc A B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : β (t - a) ∈ closure V := himg ▸ mem_image_of_mem _ hu
    have h2 : pt (c.η t) ∈ closure (F '' V) := by
      have h3 := hl _ hu
      rw [add_sub_cancel] at h3
      rw [← h3]
      exact (hF.2.mono (closure_mono hs)).image_closure ⟨_, h1, rfl⟩
    obtain ⟨u, hBu, e⟩ := hout _ (by rw [hop.frontier_eq]; exact ⟨h2, hn⟩)
    have e' : c.η (a + u) = c.η t := OnePoint.coe_injective e
    have hO : IsOpen (c.η ⁻¹' interior (c.interval (a + A) (a + B))) := isOpen_interior.preimage hc
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO (a + u) (by rw [mem_preimage, e']; exact hw')
    have h4 : c.η (a + u + ε / 2) ∈ interior (c.interval (a + A) (a + B)) := hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h5 := S26F.visit_inside one_pos hc (fun s t hst => by rw [one_mul]; exact hμ s t hst) (by linarith) h4
    linarith [h5.2]
  · have hO : IsOpen (pt ⁻¹' (F '' V)) := hop.preimage OnePoint.continuous_coe
    have hsub : pt ⁻¹' (F '' V) ⊆ c.interval (a + A) (a + B) := by
      rintro w ⟨x, hx, e⟩
      obtain ⟨u, hu, rfl⟩ := himg.symm ▸ subset_closure hx
      rw [hl u hu] at e
      exact ⟨a + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, OnePoint.coe_injective e⟩
    rintro _ ⟨x, hx, rfl⟩
    have hne : F x ≠ pole := fun h' => S25J.pole_notMem H (h' ▸ hF.1.2.2.1.mapsTo (hs hx))
    have e := N17_2Chart.pt_value hne
    refine ⟨value (F x), interior_maximal hsub hO ?_, e⟩
    show pt (value (F x)) ∈ F '' V
    rw [e]; exact ⟨x, hx, rfl⟩

/-! ## The timed disk in the closed bead -/

/-- The timed disk of the interval is the curve of the closed bead, read in the chart `φ` of the component after an automorphism. -/
theorem disk_lift (H : BeadPath γ h c a D p F o e β) (hφ : Extended φ half V) (hs : V ⊆ half) (hoA : (o : ℝ) ≤ A) (hBe : B ≤ e)
    (hin : onSphere (win (c.interval (a + A) (a + B))) = F '' V) (hq : IsTimedDisk γ h c (a + A) (a + B) q) :
    ∃ S m, Auto S m ∧ (∀ u : ℝ≥0, (u : ℝ) ≤ B - A → β (A + u) = φ (S (q.2 u))) ∧ q.1 = chg γ hWin (localCoord (F ∘ φ ∘ S)) h := by
  obtain ⟨G, hG, hf, hc⟩ := hq.chart
  have hF : Extended F half D := H.chart.1
  have hD := S25J.pole_notMem H
  have hE : Extended (F ∘ φ) half (F '' V) := ext_comp hF hD hφ hs
  set U : Set ℂ := points (win (c.interval (a + A) (a + B))) with hU
  have hG1 : Extended G half (pt '' U) := hG
  have hE1 : Extended (F ∘ φ) half (pt '' U) := by rw [show pt '' U = F '' V from hin]; exact hE
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  obtain ⟨k', l'⟩ := S34J1.chart_local hE1
  obtain ⟨p', m', r', s', hdet, hM⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hA : Auto S (realMobius p' m' r' s') := ⟨S34J1.conf_mob hdet, QuantumZipper.CA.bijOn_realMobius_H hdet, hS⟩
  have hAB : (a + B) - (a + A) = B - A := by ring
  have hlt : 0 < B - A := by have := hq.lt; linarith
  have hGS : ∀ x ∈ half, G x = F (φ (S x)) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : realMobius p' m' r' s' z ∈ IGBlueprint.H := hA.bij.mapsTo hz
    rw [hS z hz]
    show G (pt z) = (F ∘ φ) (pt _)
    rw [l z hz, l' _ h1, hM hz]; rfl
  have hvis : ∀ u : ℝ≥0, (u : ℝ) ≤ B - A → q.2 u ∈ half → β (A + u) = φ (S (q.2 u)) := fun u hu hh => by
    have h1 : S (q.2 u) ∈ half := hA.img ▸ mem_image_of_mem S hh
    have h2 : φ (S (q.2 u)) ∈ V := hφ.1.2.2.1.mapsTo h1
    have h3 : F (β (A + u)) = F (φ (S (q.2 u))) := by
      rw [← hGS _ hh, hc u (by rw [hAB]; exact hu), H.lift _ ⟨by linarith [u.2], by linarith⟩, add_assoc]
    have h4 : β (A + u) ∈ V := S25FL4.plane_visits hF hs (S25J.mem_closure H _) ⟨_, h2, h3.symm⟩
    exact hF.1.2.2.1.injOn (hs h4) (hs h2) h3
  refine ⟨S, _, hA, fun u hu => ?_, ?_⟩
  · have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ B - A ↔ u ≤ (B - A).toNNReal := fun u => (Real.le_toNNReal_iff_coe_le hlt.le).symm
    have h1 : leb {u : ℝ≥0 | u ≤ (B - A).toNNReal ∧ u ∉ {u | q.2 u ∈ half}} = 0 := by
      have h2 := hq.bdry
      simp only [hAB, hle] at h2
      exact h2
    have h2 := S26DU.dense_times (Real.toNNReal_pos.2 hlt) h1
    have hcl : ∀ w : ℝ≥0, (w : ℝ) ≤ B - A → S (q.2 w) ∈ closure half := fun w hw =>
      hA.img_cl ▸ mem_image_of_mem S (hq.onto ▸ mem_image_of_mem _ (show (w : ℝ) ≤ _ by rw [hAB]; exact hw))
    have h3 : ContinuousOn (fun w : ℝ≥0 => φ (S (q.2 w))) (Iic (B - A).toNNReal) :=
      hφ.2.comp (S.continuous.comp q.2.continuous).continuousOn fun w hw => hcl w ((hle w).2 hw)
    have h4 : ContinuousOn (fun w : ℝ≥0 => β (A + w)) (Iic (B - A).toNNReal) :=
      (H.cont.comp (continuous_const.add NNReal.continuous_coe)).continuousOn
    exact EqOn.of_subset_closure (s := {u | q.2 u ∈ half} ∩ Iic (B - A).toNNReal) (fun w hw => hvis w ((hle w).2 hw.2) hw.1) h4 h3
      inter_subset_right h2 ((hle u).1 hu)
  · rw [hf]
    exact chg_congr (fun z hz => by
      show value (G (pt z)) = value (F (φ (S (pt z)))); rw [hGS _ ⟨z, hz, rfl⟩]) h

end MoT.S27CB
