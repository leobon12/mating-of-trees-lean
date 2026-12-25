import MoT.Num.N23_cover_defs
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N6_1Curve

/-! # 23.6 (the rays), the covering: bounded windows from the plane

`MoT.N23.Cover.freshPieces_of_core`: `FreshPieces` follows from the same statement for the rays of the canonical plane field
(`CoreRay`). A ray of a bounded window starts like a ray of a plane field which has the property, and first visits are kept by
the order isomorphism between the two starts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin (mem_around)

namespace MoT.N23.Cover

/-- Every piece of first visits of a ray of the canonical plane field is covered. -/
def CoreRay (k : ℝ) : Prop :=
  ∀ S : Set Curve, (∀ᵐ C ∂adjLaw k 0 0, C ∈ S) →
    ∀ (z : ℂ) (θ : ℝ) (L : PlaneField → Ray), ordinarySample (plaw (sd k)) (.plane (period k)) k z θ id L →
      ∀ᵐ h ∂plaw (sd k), ∀ u v, (Passage.ray ⊤ z (L h) k θ).freshInterval u v →
        ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S ((Passage.ray ⊤ z (L h) k θ).piece u v) s

/-- First visits and their pieces are kept by an order isomorphism of initial times. -/
theorem fresh_transfer {c a : Passage} {T T' : ℝ} (e : Iic T ≃o Iic T') (h : ∀ r : Iic T, a.pos (e r) = c.pos r)
    (ha : a.I = univ) (hla : ∀ s, a.localArc s) (hcI : ∀ q ≤ T, q ∈ c.I) {u v : ℝ} (hv : v < T)
    (hfr : c.freshInterval u v) : ∃ u' v', a.freshInterval u' v' ∧ c.piece u v = a.piece u' v' := by
  classical
  let σ : ℝ → ℝ := fun r => if hr : r ≤ T then ((e ⟨r, hr⟩ : Iic T') : ℝ) else 0
  have hσ : ∀ r (hr : r ≤ T), σ r = ((e ⟨r, hr⟩ : Iic T') : ℝ) := fun r hr => dite_eq_left hr
  have hσm : StrictMonoOn σ (Iic T) := fun x hx y hy hxy => by
    rw [hσ x hx, hσ y hy]
    exact e.strictMono (show (⟨x, hx⟩ : Iic T) < ⟨y, hy⟩ from hxy)
  have hσc : ContinuousOn σ (Iic T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Iic T).domRestrict σ = fun q => ((e q : Iic T') : ℝ) := by
      funext q; exact hσ q q.2
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  have huv : u < v := hfr.1
  have huT : u ≤ T := (huv.trans hv).le
  have hvT : v ≤ T := hv.le
  have hu'v' : σ u < σ v := hσm huT hvT huv
  have hL : 0 < σ v - σ u := by linarith
  -- the inverse on the initial times
  have hback : ∀ s' (hs' : s' ≤ T'), σ (e.symm ⟨s', hs'⟩ : ℝ) = s' := fun s' hs' => by
    rw [hσ _ (e.symm ⟨s', hs'⟩).2, Subtype.coe_eta, e.apply_symm_apply]
  have hposσ : ∀ r ≤ T, a.pos (σ r) = c.pos r := fun r hr => by
    rw [hσ r hr]; exact h ⟨r, hr⟩
  have hfresh : ∀ s' ∈ Icc (σ u) (σ v), a.fresh s' := by
    intro s' hs'
    have hs'T : s' ≤ T' := hs'.2.trans (by rw [hσ v hvT]; exact (e ⟨v, hvT⟩).2)
    set s : ℝ := (e.symm ⟨s', hs'T⟩ : ℝ) with hs
    have hsT : s ≤ T := (e.symm ⟨s', hs'T⟩).2
    have hσs : σ s = s' := hback s' hs'T
    have hsuv : s ∈ Icc u v := by
      constructor
      · by_contra hcon
        have := hσm hsT huT (not_le.1 hcon)
        rw [hσs] at this
        exact absurd hs'.1 (not_le.2 this)
      · by_contra hcon
        have := hσm hvT hsT (not_le.1 hcon)
        rw [hσs] at this
        exact absurd hs'.2 (not_le.2 this)
    have hsT' : s < T := lt_of_le_of_lt hsuv.2 hv
    refine ⟨hla s', ⟨by rw [ha]; trivial, le_refl s'⟩, fun N hN => ?_⟩
    have hN₀ : Iio T ∩ σ ⁻¹' N ∈ 𝓝 s :=
      inter_mem (Iio_mem_nhds hsT') ((hσc.continuousAt (Iic_mem_nhds hsT')).preimage_mem_nhds (by rwa [hσs]))
    have h1 := (hfr.2.2 s hsuv).2.2 _ hN₀
    rw [← hposσ s hsT, hσs] at h1
    refine fun h2 => h1 (closure_mono ?_ h2)
    rintro _ ⟨q', ⟨⟨-, hq'⟩, hq'N⟩, rfl⟩
    have hq'T : q' ≤ T' := le_trans hq' hs'T
    set q : ℝ := (e.symm ⟨q', hq'T⟩ : ℝ) with hq
    have hqT : q ≤ T := (e.symm ⟨q', hq'T⟩).2
    have hσq : σ q = q' := hback q' hq'T
    have hqs : q ≤ s := by
      have : (⟨q', hq'T⟩ : Iic T') ≤ ⟨s', hs'T⟩ := hq'
      exact e.symm.monotone this
    refine ⟨q, ⟨⟨hcI q hqT, hqs⟩, fun hc => hq'N ?_⟩, by rw [← hposσ q hqT, hσq]⟩
    have := hc.2
    rwa [mem_preimage, hσq] at this
  refine ⟨σ u, σ v, ⟨hu'v', by rw [ha]; exact subset_univ _, hfresh⟩, ?_⟩
  -- the two pieces are one curve
  have hmem : ∀ x : unitInterval, u + (v - u) * (x : ℝ) ∈ Icc u v := fun x =>
    ⟨by have := mul_nonneg (sub_nonneg.2 huv.le) x.2.1; linarith,
      by have := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.2 huv.le); linarith⟩
  have hmem' : ∀ x : unitInterval, σ u + (σ v - σ u) * (x : ℝ) ∈ Icc (σ u) (σ v) := fun x =>
    ⟨by have := mul_nonneg hL.le x.2.1; linarith,
      by have := mul_le_mul_of_nonneg_left x.2.2 hL.le; linarith⟩
  have hIT : ∀ x : unitInterval, u + (v - u) * (x : ℝ) ≤ T := fun x => (hmem x).2.trans hvT
  have hpc : Continuous fun x : unitInterval => pt (c.pos (u + (v - u) * (x : ℝ))) := by
    refine OnePoint.continuous_coe.comp (continuous_iff_continuousAt.2 fun x => ?_)
    obtain ⟨d, hd, -, hc, -, -⟩ := (hfr.2.2 _ (hmem x)).1
    exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).comp
      (f := fun x : unitInterval => u + (v - u) * (x : ℝ)) (by fun_prop)
  have hqc : Continuous fun x : unitInterval => pt (a.pos (σ u + (σ v - σ u) * (x : ℝ))) := by
    refine OnePoint.continuous_coe.comp (continuous_iff_continuousAt.2 fun x => ?_)
    obtain ⟨d, hd, -, hc, -, -⟩ := hla (σ u + (σ v - σ u) * (x : ℝ))
    exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).comp
      (f := fun x : unitInterval => σ u + (σ v - σ u) * (x : ℝ)) (by fun_prop)
  let p : RawCurve := ⟨fun x => pt (c.pos (u + (v - u) * (x : ℝ))), hpc⟩
  let q : RawCurve := ⟨fun x => pt (a.pos (σ u + (σ v - σ u) * (x : ℝ))), hqc⟩
  have hp : c.piece u v = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun x => rfl
  have hq : a.piece (σ u) (σ v) = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun x => rfl
  have hψmem : ∀ x : unitInterval, (σ (u + (v - u) * (x : ℝ)) - σ u) / (σ v - σ u) ∈ unitInterval := fun x => by
    have h1 := hσm.monotoneOn huT (hIT x) (hmem x).1
    have h2 := hσm.monotoneOn (hIT x) hvT (hmem x).2
    exact ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by linarith)⟩
  let ψ : unitInterval → unitInterval := fun x => ⟨_, hψmem x⟩
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine (Continuous.sub (hσc.comp_continuous (by fun_prop) hIT) continuous_const).div_const _
  have hψm : Monotone ψ := fun x y hxy => by
    have hxy' : u + (v - u) * (x : ℝ) ≤ u + (v - u) * (y : ℝ) := by
      have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ y from hxy) (sub_nonneg.2 huv.le)
      linarith
    exact div_le_div_of_nonneg_right (by have := hσm.monotoneOn (hIT x) (hIT y) hxy'; linarith) hL.le
  have hψ0 : ψ 0 = 0 := Subtype.ext (by
    show (σ (u + (v - u) * ((0 : unitInterval) : ℝ)) - σ u) / (σ v - σ u) = 0
    simp)
  have hψ1 : ψ 1 = 1 := Subtype.ext (by
    show (σ (u + (v - u) * ((1 : unitInterval) : ℝ)) - σ u) / (σ v - σ u) = 1
    rw [Set.Icc.coe_one, mul_one, add_sub_cancel, div_self hL.ne'])
  have hcomp : N6_1.compRaw q hψc = p := by
    refine ContinuousMap.ext fun x => ?_
    show pt (a.pos (σ u + (σ v - σ u) * (ψ x : ℝ))) = pt (c.pos (u + (v - u) * (x : ℝ)))
    have e1 : σ u + (σ v - σ u) * (ψ x : ℝ) = σ (u + (v - u) * (x : ℝ)) := by
      show σ u + (σ v - σ u) * ((σ (u + (v - u) * (x : ℝ)) - σ u) / (σ v - σ u)) = _
      rw [mul_div_cancel₀ _ hL.ne']
      ring
    rw [e1, hposσ _ (hIT x)]
  rw [hp, hq, ← hcomp]
  exact N6_1.ofRaw_compRaw hψc hψm hψ0 hψ1

/-- **The bounded windows follow from the plane.** -/
theorem freshPieces_of_core {k : ℝ} (hk : flowing k) (hcore : CoreRay k) : FreshPieces k := by
  intro S hS V w θ hw hV hVc
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  choose L hLm hL hLj using fun θ' => exists_ray_sample hk hF θ' w
  let Q : ℝ → PlaneField → Prop := fun θ' g => Rd hk hG F θ' w g ∧
    (∀ u v, (Passage.ray ⊤ w (L θ' g) k θ').freshInterval u v →
      ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S ((Passage.ray ⊤ w (L θ' g) k θ').piece u v) s) ∧
    ∃ j : ℤ, L θ' g = ((ray F θ' w g).addIndex j).sequence
  have hQ : ∀ θ', ∀ᵐ g ∂plaw (sd k), Q θ' g := by
    intro θ'
    have hord : ordinarySample (plaw (sd k)) (.plane (period k)) k w θ' id (L θ') := by
      have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k w θ' id (L θ') := ⟨fits_plane hk, ⟨aemeasurable_id, Measure.map_id⟩, hL θ'⟩
      rwa [sd_r hk] at this
    filter_upwards [ae_rd hk hG hF θ' w, hcore S hS w θ' (L θ') hord, hLj θ'] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [typical_ht hk hG hQ V w θ hw hV hVc] with y hy
  intro hcpt u v hfr s hs
  obtain ⟨hyb, hseen⟩ := hy hcpt
  have hPd := pd_of_ht (hk := hk) (hG := hG) hyb hcpt
  set c := Passage.ray V w y.1 k θ with hc
  have hfi := hPd.fine
  have hvI : v ∈ c.I := hfr.2.1 ⟨hfr.1.le, le_rfl⟩
  have hvA : v ∈ N25_6Fin.Alive (around V w) y.1 := hvI
  have hcpos : ∀ q ∈ N25_6Fin.Alive (around V w) y.1, c.pos q = N25_6Fin.posAt (around V w) y.1 q + w :=
    fun q hq => hfi.pos_eq hq
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hvA
  -- a rational window around the past
  set K : Set ℂ := (fun q => q + w) '' (y.1 n).trace v with hK
  have hKV : K ⊆ points V := by
    rintro _ ⟨_, rfl | ⟨q, hq, rfl⟩, rfl⟩
    · show 0 + w ∈ points V
      rwa [zero_add]
    · exact mem_around.1 (hfi.walks.inside n q (le_trans hq hvn))
  have hadd : Continuous fun q : ℂ => q + w := continuous_id.add continuous_const
  obtain ⟨b, hb1, -, hb3⟩ := exists_cw (((hPd.rg.adm n).compact_trace v).image hadd)
    ((connected_trace (hPd.rg.adm n).tendsto (hPd.rg.adm n).continuous_η v).image _
      hadd.continuousOn) V.isOpen hKV
  have hNV : cw b ≤ V := subset_closure.trans hb3
  have hzN : w ∈ points (cw b) := hb1 ⟨0, mem_insert _ _, zero_add _⟩
  obtain ⟨g, ⟨hrd, hcg, j, hj⟩, hgf⟩ := hseen b ⟨compact_cw b, hb3⟩ ⟨_, hzN⟩
  have hpast : ∀ q ≤ v, N25_6Fin.posAt (around V w) y.1 q + w ∈ points (cw b) :=
    fun q hq => hb1 ⟨_, mem_insert_of_mem _ ⟨q, hq, rfl⟩, by rw [hpos q hq]⟩
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_proper hPd hrd hNV hgf hzN hvA hpast
  have hTI : ∀ q ≤ T, q ∈ N25_6Fin.Alive (around V w) y.1 := fun q hq => low_alive hTa hq
  -- the ray of the plane field
  set a := Passage.ray ⊤ w (L θ g) k θ with ha
  have ha' : a = Passage.fromRay ⊤ w ((ray F θ w g).addIndex j).sequence (.flow k 0 0) θ 0 := by
    rw [ha, hj]; rfl
  have hn := hrd.nice
  have haI : a.I = univ := by rw [ha']; exact hn.alive j w
  have hapos : ∀ t, a.pos t = ln F θ w g t := fun t => by rw [ha']; exact hn.pos_eq t
  have hla : ∀ t, a.localArc t := fun t => by
    have hip : IsPath a := by rw [ha']; exact hn.isPath
    exact hip.arc t (by rw [haI]; trivial)
  obtain ⟨u', v', hfr', heq⟩ := fresh_transfer (c := c) (a := a) e
    (fun r => (hapos _).trans ((he r).trans (hcpos r (hTI r r.2)).symm)) haI hla (fun q hq => hTI q hq) hvT hfr
  rw [heq]
  exact hcg u' v' hfr' s hs

end MoT.N23.Cover
