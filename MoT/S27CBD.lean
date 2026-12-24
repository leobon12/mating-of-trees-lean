import IGBlueprint.Lib.N11_4RdnCore
import MoT.S27CBA
import MoT.S35S4BB
import MoT.Sk27Def

/-!
# 27.C2, part D: one gap

Deterministic. `one_gap`: the timed disk `q` of a gap, moved to the chosen embedding of its rooted disk by an affine map `T`, is the curve in the closed
bead, read through one closed chart `emb` of the component (outward chart of the bead). `isComp_out`, `halfChain_eq`: the components of the outward chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CB

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sec25Comp

/-! ## The outward chord -/

theorem ext_exchange : Extended exchange half half := N7_4.stripChart_exchange.1.1

/-- The components of the outward chord are the images of the components of the inward one. -/
theorem isComp_out (Γ : Curve) (V : Region) : IsComp (half \ ((Γ.map exchange).rev).trace) (exchange '' V) ↔ V ∈ Γ.faces := by
  have hi : Function.Injective exchange := N7_1C.exchange_injective
  have hS : half \ ((Γ.map exchange).rev).trace = exchange '' (half \ Γ.trace) := by
    rw [N11_4Rdn.trace_rev', N53_2Fin.trace_map_on N17_2Rev.continuous_exchange.continuousOn, image_sdiff hi, ext_exchange.1.2.2.1.image_eq]
  have key : ∀ z ∈ half \ Γ.trace, connectedComponentIn (exchange '' (half \ Γ.trace)) (exchange z) =
      exchange '' connectedComponentIn (half \ Γ.trace) z := fun z hz =>
    N36_2Fin.Phy.comp_map N17_2Rev.continuous_exchange.continuousOn hi.injOn sdiff_subset hz
  unfold Curve.faces componentsOf IsComp
  rw [hS]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact ⟨z, hz, hi.image_injective (e.trans (key z hz))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, mem_image_of_mem _ hz, (key z hz).symm⟩

theorem halfChain_eq {r : RawChain (Dec hWin 1)} {i : ℕ} {l : ℝ} {p : Dec hWin 1} (hi : r i = some (l, p)) :
    Sk27.halfChain r i = some (l, p.1, fun _ => ((inChord p).map exchange).rev) := by
  simp [Sk27.halfChain, outwards, chorded, RawChain.map, hi]

theorem forget_half (r : RawChain (Dec hWin 1)) : forget (Sk27.halfChain r) = forget r := by
  funext i
  rcases hi : r i with _ | ⟨l, p⟩ <;> simp [forget, Sk27.halfChain, outwards, chorded, RawChain.map, hi]

/-! ## Charts -/

/-- The local form of a closed chart is a conformal map. -/
theorem conf_of_ext {f : SphereMap} {V : Region} {U : Window} (hf : Extended f half V) (hV : pole ∉ V) (hU : ∀ w, pt w ∈ V → w ∈ points U) :
    Conf (localCoord f) hWin U ∧ ∀ z ∈ points hWin, f (pt z) = pt (localCoord f z) := by
  have e : pt '' (pt ⁻¹' V) = V := by
    refine image_preimage_eq_of_subset fun x hx => ?_
    exact ⟨value x, N17_2Chart.pt_value fun h => hV (h ▸ hx)⟩
  obtain ⟨h1, h2⟩ := S34J1.chart_local (U := pt ⁻¹' V) (e.symm ▸ hf)
  exact ⟨⟨h1.1, h1.2.injOn, fun z hz => hU _ (h1.2.mapsTo hz)⟩, h2⟩

/-- The affine homeomorphism of the sphere. -/
def aff (a b : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph :=
  (HydroBdry.mulH (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).trans (SphereRiemann.shiftH (b : ℂ))

theorem aff_eq (a b : ℝ) (ha : 0 < a) (x : Sph) : aff a b ha x = atInfinity (affChart a b) x := by
  induction x using OnePoint.rec <;> rfl

theorem aff_auto (a b : ℝ) (ha : 0 < a) : Auto (aff a b ha) (affChart a b) :=
  ⟨(S35S4B.confOnto_aff b ha).conf, (S35S4B.confOnto_aff b ha).2, fun _ _ => rfl⟩

/-! ## One gap -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {D V : Region} {p : Dec hWin 1} {F φ : SphereMap} {o e a b : ℝ≥0} {β : ℝ → Sph} {q : TDisk}

/-- What one gap gives: the affine map `T` from the chosen embedding to the timed disk, and the closed chart `emb` of the component. -/
structure GapChart (γ : ℝ) (p : Dec hWin 1) (β : ℝ → Sph) (V : Region) (a b : ℝ≥0) (q : TDisk) (T : Sph ≃ₜ Sph) (emb : SphereMap) : Prop where
  affine : ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ (q.disk γ).rep = chg γ hWin (affChart a₀ b₀) q.1 ∧ ∀ x, T x = atInfinity (affChart a₀ b₀) x
  closed : T '' closure half = closure half
  img : emb '' half = exchange '' V
  ext : Extended emb half (emb '' half)
  field : (q.disk γ).rep = chg γ hWin (localCoord emb) p.1
  curve : ∀ u ∈ Icc a b, exchange (β u) = emb (T.symm (q.2 (u - a)))

theorem one_gap (H : BeadPath γ h c 0 D p F o e β) (hV : V ∈ (inChord p).faces) (hφ : Extended φ half V) (hoA : (o : ℝ) ≤ a)
    (hBe : (b : ℝ) ≤ e) (hin : onSphere (win (c.interval a b)) = F '' V) (hq : IsTimedDisk γ h c a b q) :
    ∃ T emb, GapChart γ p β V a b q T emb := by
  have hs : V ⊆ half := fun x hx => (N49_3Fin.face_sub hV hx).1
  have hF : Extended F half D := H.chart.1
  have hD := S25J.pole_notMem H
  obtain ⟨S, m, hS, hc, hf⟩ := disk_lift (A := (a : ℝ)) (B := (b : ℝ)) H hφ hs hoA hBe (by rw [zero_add, zero_add]; exact hin)
    (by rw [zero_add, zero_add]; exact hq)
  obtain ⟨a₀, b₀, ha, hr⟩ := S35S4B.same_of_mk (RDisk.mk_rep (q.disk γ)).symm
  have hT := aff_auto a₀ b₀ ha
  set T := aff a₀ b₀ ha with hTd
  have hg : Extended (φ ∘ (T.trans S)) half V := (hT.comp hS).ext hφ
  have hp0 : pole ∉ half := N17_2Comp.pole_not_mem_half
  have hE : Extended (exchange ∘ (φ ∘ (T.trans S))) half (exchange '' V) := ext_comp ext_exchange hp0 hg hs
  have hEh : exchange '' V ⊆ half := (image_mono hs).trans ext_exchange.1.2.2.1.image_eq.subset
  have himg := hE.1.2.2.1.image_eq
  refine ⟨T, exchange ∘ (φ ∘ (T.trans S)), ⟨a₀, b₀, ha, hr, aff_eq a₀ b₀ ha⟩, hT.img_cl, himg, by rw [himg]; exact hE, ?_, fun u hu => ?_⟩
  · have hFS : Extended (F ∘ (φ ∘ S)) half (F '' V) := ext_comp hF hD (hS.ext hφ) hs
    have hFV : pole ∉ F '' V := fun ⟨x, hx, e⟩ => hD (e ▸ hF.1.2.2.1.mapsTo (hs hx))
    have hFx : Extended (F ∘ exchange) half D := by
      have := ext_comp hF hD ext_exchange subset_rfl
      rwa [hF.1.2.2.1.image_eq] at this
    obtain ⟨c1, -⟩ := conf_of_ext (U := ⊤) hFS hFV fun _ _ => trivial
    obtain ⟨c2, -⟩ := conf_of_ext (U := ⊤) hFx hD fun _ _ => trivial
    obtain ⟨c3, l3⟩ := conf_of_ext (U := hWin) hE (fun h => hp0 (hEh h)) fun w hw => by
      obtain ⟨z, hz, e⟩ := hEh hw
      exact OnePoint.coe_injective e ▸ hz
    rw [hr, H.bead.field, chg_comp γ c2 c3, show q.1 = chg γ hWin (localCoord (F ∘ (φ ∘ S))) h from hf, chg_comp γ c1 hT.conf]
    refine chg_congr (fun z hz => ?_) h
    show value (F (φ (S (pt (affChart a₀ b₀ z))))) = value (F (exchange (pt (localCoord (exchange ∘ (φ ∘ (T.trans S))) z))))
    rw [← l3 z hz]
    show _ = value (F (exchange (exchange (φ (S (T (pt z)))))))
    rw [N3_2.exchange_exchange]
    rfl
  · have h1 : ((u - a : ℝ≥0) : ℝ) = u - a := NNReal.coe_sub hu.1
    have h2 := hc (u - a) (by rw [h1]; exact sub_le_sub_right (NNReal.coe_le_coe.2 hu.2) _)
    rw [h1, add_sub_cancel] at h2
    rw [h2]
    show _ = exchange (φ (S (T (T.symm (q.2 (u - a))))))
    rw [T.apply_symm_apply]

theorem GapChart.pole {T : Sph ≃ₜ Sph} {emb : SphereMap} (H : GapChart γ p β V a b q T emb) : T.symm pole = pole := by
  obtain ⟨a₀, b₀, -, -, h⟩ := H.affine
  rw [T.symm_apply_eq, h]; rfl

end MoT.S27CB
