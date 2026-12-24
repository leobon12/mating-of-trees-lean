import MoT.Sec19N4
import MoT.AncLen
import MoT.Anc_3_1
import MoT.Pf.S17_N17_6
import MoT.Pf.S17_RerootAC
import MoT.Pf.S18_N4
import MoT.Pf.S19_N19_3i
import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N27_5SitesRuns
import MoT.Pf.S19_N19_4
import MoT.Pf.S19_N19_4bH
import MoT.Pf.S19_N19_4bI

/-!
# 19.N19.4 (walk and arc) at a time `a`, with one function for both sides

The statements at time `0` (`MoT.Pf.S19_N19_4bI.n19_4_walk`, `MoT.Pf.S19_N19_4bH.n19_4_arc`) are applied to the field and
curve re-rooted at `a` and dilated, which are again a coupling (`coupled_reroot`, `n17_6_pair`). The dilation depends on
the sample. It passes through the walks because the walks of a typical contour are equivariant under the dilation which
relates two typical contours: `Wit` holds the walks up to all dilations at once. Charts, blocks and mergers are carried by
a similarity of the plane, and the filled piece in the chart does not move, so the function of `n19_4_arc` serves at `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Pointwise

namespace MoT.Pf.S19_N5arc

open MoT MoT.Sfc MoT.Anc MoT.S19
open IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N17_3Fin
open MoT.Pf.S17_N17_2 MoT.Pf.S18_N4 MoT.Pf.S19_N19_3

local notation "I" => unitInterval

/-! ### Curves under a homeomorphism of the sphere -/

theorem map_map (A : Curve) (S T : Sph ≃ₜ Sph) : (A.map S).map T = A.map (T ∘ S) :=
  IGBlueprint.Lib.N15_8Fin.map_comp S.continuous T.continuous

theorem map_symm (A : Curve) (T : Sph ≃ₜ Sph) : (A.map T).map T.symm = A := by
  rw [map_map]
  have e : (T.symm ∘ T : Sph → Sph) = id := funext fun x => T.symm_apply_apply x
  rw [e]
  exact IGBlueprint.Lib.N1_1.map_id A

/-- The clock of the image of a nonconstant curve. -/
theorem move (Φ : Sph ≃ₜ Sph) {A : Curve} (hA : A.Nontrivial) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ContinuousOn φ I ∧
      Clocked (A.map Φ) (Φ ∘ A.run) φ := by
  obtain ⟨φ, h⟩ := clocked_fun (homeo_run (c := A) Φ)
  change Clocked (A.map Φ) (Φ ∘ A.run) φ at h
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have h1I : (1 : ℝ) ∈ I := unitInterval.one_mem
  have hstr : StrictMonoOn φ I := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (h.mono hs ht hst.le) fun e => ?_
    obtain ⟨x, hx, hne⟩ := IGBlueprint.Lib.N27_5.rep_no_constant hA ⟨s, hs⟩ ⟨t, ht⟩ hst
    have hsx : s ≤ (x : ℝ) := hx.1
    have hxt : (x : ℝ) ≤ t := hx.2
    have e1 : φ x = φ s :=
      le_antisymm (e ▸ h.mono x.2 ht hxt) (h.mono hs x.2 hsx)
    have e2 : Φ (A.run x) = Φ (A.run s) := by
      have a1 := h.run _ x.2
      have a2 := h.run _ hs
      rw [e1] at a1
      exact a1.symm.trans a2
    exact hne ((IGBlueprint.Lib.N1_2.run_eq_rep A x).symm.trans
      ((Φ.injective e2).trans (IGBlueprint.Lib.N1_2.run_eq_rep A ⟨s, hs⟩)))
  have hφ0 : φ 0 = 0 := by
    obtain ⟨u, hu, e⟩ := h.surj h0I
    have k := h.mono h0I hu hu.1
    rw [e] at k
    exact le_antisymm k (h.maps h0I).1
  have hφ1 : φ 1 = 1 := by
    obtain ⟨u, hu, e⟩ := h.surj h1I
    have k := h.mono hu h1I hu.2
    rw [e] at k
    exact le_antisymm (h.maps h1I).2 k
  have hφc : ContinuousOn φ I := by
    have hm : Monotone fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun u v huv =>
      Subtype.coe_le_coe.1 (h.mono u.2 v.2 huv)
    have hsur : Function.Surjective fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun v => by
      obtain ⟨u, hu, he⟩ := h.surj v.2
      exact ⟨⟨u, hu⟩, Subtype.ext he⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (hm.continuous_of_surjective hsur)
  exact ⟨φ, hstr, hφ0, hφ1, hφc, h⟩

/-- A part of the image is the image of the part. -/
theorem part_clock (Φ : Sph ≃ₜ Sph) {A : Curve} {φ : ℝ → ℝ} (hs : StrictMonoOn φ I)
    (h : Clocked (A.map Φ) (Φ ∘ A.run) φ) {s t : ℝ} (hsI : s ∈ I) (htI : t ∈ I) (hst : s ≤ t) :
    (A.map Φ).part (φ s) (φ t) = (A.part s t).map Φ := by
  rw [← part_move A Φ s t]
  rcases hst.lt_or_eq with hlt | rfl
  · exact h.part (homeo_run (c := A) Φ) hsI htI hst (hs hsI htI hlt)
  · refine congrArg Curve.ofFun (funext fun r => ?_)
    have e1 : φ s + (φ s - φ s) * r = φ s := by ring
    have e2 : s + (s - s) * r = s := by ring
    rw [e1, e2]
    exact h.run s hsI

/-- The merger is carried by a homeomorphism. -/
theorem tail_move (Φ : Sph ≃ₜ Sph) {A B : Curve} (hA : A.Nontrivial) (hB : B.Nontrivial) {m : ℝ × ℝ}
    (hm : IsLeast (A.tailPairs B) m) :
    ∃ m' : ℝ × ℝ, IsLeast ((A.map Φ).tailPairs (B.map Φ)) m' ∧ (A.map Φ).part 0 m'.1 = (A.part 0 m.1).map Φ := by
  obtain ⟨φ, hφs, hφ0, hφ1, -, hφ⟩ := move Φ hA
  obtain ⟨ψ, hψs, hψ0, hψ1, -, hψ⟩ := move Φ hB
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have h1I : (1 : ℝ) ∈ I := unitInterval.one_mem
  have sub : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ I := fun x hx => Ioo_subset_Icc_self hx
  have inI : ∀ {χ : ℝ → ℝ}, StrictMonoOn χ I → χ 0 = 0 → χ 1 = 1 → ∀ x ∈ Ioo (0 : ℝ) 1, χ x ∈ Ioo (0 : ℝ) 1 := by
    intro χ hχ h0 h1 x hx
    constructor
    · rw [← h0]; exact hχ h0I (sub x hx) hx.1
    · rw [← h1]; exact hχ (sub x hx) h1I hx.2
  have par : ∀ {C : Curve} {χ : ℝ → ℝ}, StrictMonoOn χ I → χ 1 = 1 → Clocked (C.map Φ) (Φ ∘ C.run) χ →
      ∀ s ∈ I, (C.map Φ).part (χ s) 1 = (C.part s 1).map Φ := by
    intro C χ hχ h1 h s hs
    have := part_clock Φ hχ h hs h1I hs.2
    rwa [h1] at this
  obtain ⟨⟨hm1, hm2, he⟩, hlow⟩ := hm
  refine ⟨(φ m.1, ψ m.2), ⟨⟨inI hφs hφ0 hφ1 _ hm1, inI hψs hψ0 hψ1 _ hm2, ?_⟩, ?_⟩, ?_⟩
  · show (A.map Φ).part (φ m.1) 1 = (B.map Φ).part (ψ m.2) 1
    rw [par hφs hφ1 hφ _ (sub _ hm1), par hψs hψ1 hψ _ (sub _ hm2), he]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    change x ∈ Ioo (0 : ℝ) 1 at hx
    change y ∈ Ioo (0 : ℝ) 1 at hy
    obtain ⟨s, hs, hsx⟩ := hφ.surj (sub _ hx)
    obtain ⟨t, ht, hty⟩ := hψ.surj (sub _ hy)
    have ends : ∀ {χ : ℝ → ℝ}, χ 0 = 0 → χ 1 = 1 → ∀ u ∈ I, χ u ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 := by
      intro χ h0 h1 u hu h
      refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
      · rw [← e, h0] at h; exact lt_irrefl _ h.1
      · rw [e, h1] at h; exact lt_irrefl _ h.2
    have hs' := ends hφ0 hφ1 s hs (hsx ▸ hx)
    have ht' := ends hψ0 hψ1 t ht (hty ▸ hy)
    have e1 : (A.part s 1).map Φ = (B.part t 1).map Φ := by
      rw [← par hφs hφ1 hφ s hs, ← par hψs hψ1 hψ t ht, hsx, hty]
      exact hxy
    have e2 : A.part s 1 = B.part t 1 := by
      have := congrArg (fun C : Curve => C.map Φ.symm) e1
      simpa only [map_symm] using this
    have := hlow (show (s, t) ∈ A.tailPairs B from ⟨hs', ht', e2⟩)
    refine ⟨?_, ?_⟩
    · show φ m.1 ≤ x
      rw [← hsx]
      exact hφs.monotoneOn (sub _ hm1) hs this.1
    · show ψ m.2 ≤ y
      rw [← hty]
      exact hψs.monotoneOn (sub _ hm2) ht this.2
  · have := part_clock Φ hφs hφ h0I (sub _ hm1) (sub _ hm1).1
    rwa [hφ0] at this

/-- The block of a curve is carried by a homeomorphism. -/
theorem block_move (Φ : Sph ≃ₜ Sph) {A : Curve} (hA : A.Nontrivial) (V : Region) :
    (A.map Φ).inBlock (Φ '' V) = (A.inBlock V).map Φ := by
  obtain ⟨φ, hs, h0, h1, hc, h⟩ := move Φ hA
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have eS : (A.map Φ).inRegion (Φ '' V) = φ '' A.inRegion V := by
    ext x
    constructor
    · rintro ⟨hx, hv⟩
      obtain ⟨s, hsI, rfl⟩ := h.surj hx
      rw [h.run s hsI] at hv
      exact ⟨s, ⟨hsI, Φ.injective.mem_set_image.1 hv⟩, rfl⟩
    · rintro ⟨s, ⟨hsI, hv⟩, rfl⟩
      refine ⟨h.maps hsI, ?_⟩
      rw [h.run s hsI]
      exact mem_image_of_mem Φ hv
  unfold Curve.inBlock Curve.firstIn Curve.lastIn
  rw [eS]
  set S := A.inRegion V with hS
  have hSI : S ⊆ I := fun s hs => hs.1
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, image_empty, Real.sInf_empty, Real.sSup_empty]
    have := part_clock Φ hs h h0I h0I le_rfl
    rwa [h0] at this
  have hb : BddBelow S := ⟨0, fun s hs => (hSI hs).1⟩
  have hb' : BddAbove S := ⟨1, fun s hs => (hSI hs).2⟩
  have i1 : sInf S ∈ I := closure_minimal hSI isClosed_Icc (csInf_mem_closure hne hb)
  have i2 : sSup S ∈ I := closure_minimal hSI isClosed_Icc (csSup_mem_closure hne hb')
  set ψ : ℝ → ℝ := IccExtend zero_le_one (fun u : I => φ u) with hψ
  have hψm : Monotone ψ := Monotone.IccExtend zero_le_one fun u v huv => hs.monotoneOn u.2 v.2 huv
  have hψc : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have hψe : ∀ u ∈ I, ψ u = φ u := fun u hu => by rw [hψ, IccExtend_of_mem _ _ hu]
  have eI : φ '' S = ψ '' S := image_congr fun u hu => (hψe u (hSI hu)).symm
  have m1 : sInf (φ '' S) = φ (sInf S) := by
    rw [eI, ← hψe _ i1]
    exact (hψm.map_csInf_of_continuousAt hψc.continuousAt hne hb).symm
  have m2 : sSup (φ '' S) = φ (sSup S) := by
    rw [eI, ← hψe _ i2]
    exact (hψm.map_csSup_of_continuousAt hψc.continuousAt hne hb').symm
  rw [m1, m2]
  exact part_clock Φ hs h i1 i2 (csInf_le_csSup hne hb hb')

theorem nontrivial_map (Φ : Sph ≃ₜ Sph) {A : Curve} (h : A.start ≠ A.finish) : (A.map Φ).Nontrivial := by
  obtain ⟨φ, hφ⟩ := clocked_fun (homeo_run (c := A) Φ)
  change Clocked (A.map Φ) (Φ ∘ A.run) φ at hφ
  have mem : ∀ s ∈ I, Φ (A.run s) ∈ (A.map Φ).trace := fun s hs => ⟨φ s, hφ.maps hs, hφ.run s hs⟩
  exact ⟨_, mem 0 unitInterval.zero_mem, _, mem 1 unitInterval.one_mem, fun e => h (Φ.injective e)⟩

theorem nontrivial_of_ne {A : Curve} (h : A.start ≠ A.finish) : A.Nontrivial :=
  ⟨_, ⟨0, unitInterval.zero_mem, rfl⟩, _, ⟨1, unitInterval.one_mem, rfl⟩, h⟩

/-! ### A similarity and a chart -/

theorem chart_move {a w : ℂ} (ha : a ≠ 0) {f : SphereMap} {V : Region} {x y : Sph} (hc : ChordChart f V x y) :
    ChordChart (aff a w ha ∘ f) (aff a w ha '' V) (aff a w ha x) (aff a w ha y) := by
  set T := aff a w ha with hT
  obtain ⟨⟨⟨hH, hV, hbij, hco, hd⟩, hcl⟩, hx, hy⟩ := hc
  refine ⟨⟨⟨hH, ⟨T.isOpenMap _ hV.1, hV.2.image _ T.continuous.continuousOn⟩,
    (T.injective.injOn.bijOn_image).comp hbij, T.continuous.comp_continuousOn hco, fun z hz hne => ?_⟩,
    T.continuous.comp_continuousOn hcl⟩, congrArg T hx, congrArg T hy⟩
  have hne' : f (pt z) ≠ pole := fun e => hne (by
    show T (f (pt z)) = pole
    rw [e]; rfl)
  have hz' : ∀ᶠ u in 𝓝 z, f (pt u) ≠ pole := by
    have h1 : ContinuousAt (fun u : ℂ => f (pt u)) z :=
      (hco.continuousAt (hH.1.mem_nhds hz)).comp (f := fun u : ℂ => pt u) OnePoint.continuous_coe.continuousAt
    exact h1.eventually_ne hne'
  refine (((hd z hz hne').const_mul a).add_const w).congr_of_eventuallyEq ?_
  refine hz'.mono fun u hu => ?_
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hu
  show value (T (f (pt u))) = a * value (f (pt u)) + w
  rw [← hv]
  rfl

theorem translate_eq (v : ℂ) : IGBlueprint.translate v = aff 1 v one_ne_zero := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + v) = pt (1 * z + v)
    rw [one_mul]

/-! ### The walks of two typical contours -/

/-- The walks are held up to all dilations, and they run from `0` to `∞`. -/
def Pw (γ : ℝ) (c : Contour) : Prop :=
  (∀ i, Wit γ i c (rootWalk (γ ^ 2) i c)) ∧ ∀ i, MoT.Pf.S18_N4.Ends (rootWalk (γ ^ 2) i c)

theorem ae_Pw {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, Pw γ c := by
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  exact (ae_wit hγ).and (MoT.Pf.S18_N4.ae_ends γ hγ)

theorem walk_dil {γ : ℝ} {c : Contour} {ρ : ℝ} (hρ : 0 < ρ) (h1 : Pw γ c) (h2 : Pw γ (Hb ρ c)) (i : Side) :
    rootWalk (γ ^ 2) i (Hb ρ c) = (rootWalk (γ ^ 2) i c).map (dil (Real.log ρ)) := by
  refine wit_unique (h2.1 i) ?_
  set β := Real.log ρ with hβ
  have hbe : Real.exp β = ρ := Real.exp_log hρ
  have h := (measurePreserving_add_right volume β).quasiMeasurePreserving.ae (h1.1 i)
  refine h.mono fun r hr => ?_
  have e1 : Hb (Real.exp (r + β)) c = Hb (Real.exp r) (Hb ρ c) := by
    rw [Hb_Hb, Real.exp_add, hbe]
  rw [e1] at hr
  rw [← hr, map_dil]
  congr 2
  ring

/-! ### Re-rooting in the clock of area -/

/-- A curve in quantum time is an area-time curve on another clock. -/
theorem area_good {C : Contour} (hc : Continuous C.η) (ha : MeasureTime volume C) (κ : ℝ ≃o ℝ) (h0 : κ 0 = 0) :
    areaClocked (retime C κ) = C := by
  have hc' : Continuous (retime C κ).η := hc.comp κ.continuous
  have hint : ∀ s t : ℝ, s ≤ t → (retime C κ).interval s t = C.interval (κ s) (κ t) := by
    intro s t _
    show (C.η ∘ κ) '' Icc s t = C.η '' Icc (κ s) (κ t)
    rw [image_comp, κ.image_Icc]
  have hv : ∀ s, vol s (retime C κ) = κ s := by
    intro s
    rw [vol_eq hc']
    unfold clock
    split_ifs with h
    · have hk : 0 ≤ κ s := h0 ▸ κ.monotone h
      rw [hint 0 s h, h0, ha 0 (κ s) hk, sub_zero, ENNReal.toReal_ofReal hk]
    · have hs : s ≤ 0 := (not_le.1 h).le
      have hk : κ s ≤ 0 := h0 ▸ κ.monotone hs
      rw [hint s 0 hs, h0, ha (κ s) 0 hk, zero_sub, ENNReal.toReal_ofReal (neg_nonneg.2 hk), neg_neg]
  have hg : GoodClock (retime C κ) := by
    refine ⟨hc', fun a b hab => ?_, fun a b hab => ?_⟩
    · rw [hv, hv]
      exact κ.strictMono (Rat.cast_lt.2 hab)
    · have : κ.symm a < κ.symm b := κ.symm.strictMono (Rat.cast_lt.2 hab)
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn this
      refine ⟨q, ?_, ?_⟩
      · rw [hv, ← κ.apply_symm_apply a]; exact κ.strictMono h1
      · rw [hv, ← κ.apply_symm_apply b]; exact κ.strictMono h2
  have e : areaClocked (retime C κ) = ⟨fun u => (retime C κ).η (volInv (retime C κ) u)⟩ := by
    rw [areaClocked, ite_eq_left hg]
  rw [e]
  refine congrArg Contour.mk (funext fun u => ?_)
  show C.η (κ (volInv (retime C κ) u)) = C.η u
  rw [volInv_eq hg (σ := κ) (fun t => (hv t).symm), κ.apply_symm_apply]

/-- The re-rooted quantum curve, at every time, is an area-time curve on another clock. -/
theorem ae_dec {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      η.proper ∧ Function.Surjective η.η ∧ ∀ t : ℝ, ∃ (C : Contour) (κ : ℝ ≃o ℝ), Continuous C.η ∧
        MeasureTime volume C ∧ κ 0 = 0 ∧ reroot η t = retime C κ ∧ clocked volume (reroot η t) = C := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hg
  intro η
  obtain ⟨-, hat, -⟩ := hg
  obtain ⟨-, hpr, hsur, -, -, τ, -, -, hξ⟩ := hx
  refine ⟨hpr, hsur, fun t => ?_⟩
  change ξ x = retime η τ at hξ
  have hη : η = retime (ξ x) τ.symm := by
    rw [hξ]
    show (⟨η.η⟩ : Contour) = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    congr 1
    funext u
    simp
  obtain ⟨τ', hτ0, hτ⟩ := reroot_retime (ξ x) τ.symm t
  rw [← hη] at hτ
  have hm : MeasureTime volume (reroot (ξ x) (τ.symm t)) :=
    (measureTime_volume _).2 (areaTime_reroot hat.2.2 _)
  have hcont : Continuous (reroot (ξ x) (τ.symm t)).η :=
    (hat.1.1.comp (continuous_const.add continuous_id)).sub continuous_const
  refine ⟨_, τ', hcont, hm, hτ0, hτ, ?_⟩
  rw [hτ]
  exact clocked_unique hm τ' hτ0 rfl

/-- What holds for almost every area-time contour holds after re-rooting at almost every quantum time. -/
theorem ae_times {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    (hηm : AEMeasurable (fun x => quantumCurve γ (h x) (ξ x)) P) (p : Contour → Prop)
    (hp : ∀ᵐ c ∂curveLaw γ, p c) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  have := hC.prob
  obtain ⟨S, hS, hSp, hSf⟩ := full_inside hp
  set F : Ω × ℝ → Contour := fun q => areaClocked (MoT.Pf.S19_N7rev.rr (q.2, hηm.mk _ q.1)) with hF
  have hFm : Measurable F := meas_areaClocked.comp
    (MoT.Pf.S19_N7rev.meas_rr.comp (measurable_snd.prodMk (hηm.measurable_mk.comp measurable_fst)))
  have hid : ∀ᵐ x ∂P, ∀ t, F (x, t) = clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t) := by
    filter_upwards [ae_dec hγ hC, hηm.ae_eq_mk] with x hx he t
    obtain ⟨hpr, hsur, hd⟩ := hx
    obtain ⟨C, κ, hc, hm, h0, hr, hcl⟩ := hd t
    show areaClocked (MoT.Pf.S19_N7rev.rr (t, hηm.mk _ x)) = _
    rw [← he, MoT.Pf.S19_N7rev.rr_eq (show quantumCurve γ (h x) (ξ x) ∈ Gd from ⟨hpr, hsur⟩), hcl, hr]
    exact area_good hc hm κ h0
  have h1 : ∀ t : ℝ, ∀ᵐ x ∂P, F (x, t) ∈ S := fun t => by
    filter_upwards [hid, MoT.Pf.S17_RerootAC.reroot_ac γ hγ P h ξ hC t (fun c => c ∈ S) hSf] with x hx hy
    rwa [hx t]
  have h2 : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, F (x, t) ∈ S :=
    (Measure.ae_ae_comm (μ := P) (ν := volume) (p := fun x t => F (x, t) ∈ S) (hFm hS)).2 (Eventually.of_forall h1)
  filter_upwards [h2, hid] with x hx hy
  exact hx.mono fun t ht => hSp _ (hy t ▸ ht)

/-- The area clock of a dilated curve. -/
theorem clocked_dil {c C : Contour} {κ : ℝ ≃o ℝ} (hm : MeasureTime volume C) (h0 : κ 0 = 0)
    (he : c = retime C κ) {ρ : ℝ} (hρ : 0 < ρ) : clocked volume (dilate (ρ : ℂ) c) = Hb ρ C := by
  have hr : (0 : ℝ) < ρ ^ 2 := pow_pos hρ 2
  have hm' : MeasureTime volume (Hb ρ C) := by
    intro s t hst
    have hle : (ρ ^ 2)⁻¹ * s ≤ (ρ ^ 2)⁻¹ * t := mul_le_mul_of_nonneg_left hst (inv_nonneg.2 hr.le)
    have e : (Hb ρ C).interval s t = ρ • C.interval ((ρ ^ 2)⁻¹ * s) ((ρ ^ 2)⁻¹ * t) := by
      show (fun v => (ρ : ℂ) * C.η ((ρ ^ 2)⁻¹ * v)) '' Icc s t = ρ • (C.η '' Icc _ _)
      have e1 : (fun v => (ρ ^ 2)⁻¹ * v) '' Icc s t = Icc ((ρ ^ 2)⁻¹ * s) ((ρ ^ 2)⁻¹ * t) :=
        (OrderIso.mulLeft₀ _ (inv_pos.2 hr)).image_Icc s t
      rw [← e1, ← image_smul, image_image, image_image]
      exact image_congr fun v _ => (Complex.real_smul).symm
    rw [e, Measure.addHaar_smul_of_nonneg volume hρ.le, Complex.finrank_real_complex, hm _ _ hle,
      ← ENNReal.ofReal_mul (pow_nonneg hρ.le 2)]
    congr 1
    field_simp
  set κ' : ℝ ≃o ℝ := κ.trans (OrderIso.mulLeft₀ (ρ ^ 2) hr) with hκ'
  have h0' : κ' 0 = 0 := by
    show ρ ^ 2 * κ 0 = 0
    rw [h0, mul_zero]
  have e : dilate (ρ : ℂ) c = retime (Hb ρ C) κ' := by
    rw [he]
    refine congrArg Contour.mk (funext fun u => ?_)
    show (ρ : ℂ) * C.η (κ u) = (ρ : ℂ) * C.η ((ρ ^ 2)⁻¹ * (ρ ^ 2 * κ u))
    rw [inv_mul_cancel_left₀ hr.ne']
  rw [e]
  exact clocked_unique hm' κ' h0' rfl

/-! ### The theorem -/

theorem n19_5_arco (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ A : Side → Curve × ℝ → Curve,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η a e))) V →
            BlockChart (outward η a e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (a + e.sign * s)) →
                let B := walk (γ ^ 2) η (a + e.sign * s) i
                let m := B.merger (walk (γ ^ 2) η a i)
                ∃ α : Curve, α = A (chartSide e i) (b, u) ∧ α.trace ⊆ closure half ∧ α.map f = B.part 0 m.1 := by
  obtain ⟨A, -, hA⟩ := MoT.Pf.S19_N19_4bH.n19_4_arc γ hγ
  refine ⟨A, fun P h ξ hC a => ?_⟩
  have hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ) := (anc_3_1 hγ).2.2.1 deletedPlane
  have harea : ∀ᵐ c ∂curveLaw γ, c.atArea := (MoT.Pf.S17_N1.n17_1 γ hγ).mono fun c hc => hc.1
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hpair := MoT.Pf.S17_N17_6.n17_6_pair γ hγ P h ξ hC a
  obtain ⟨h', ξ', r, hC', hae⟩ := coupled_reroot hC hm harea hclock a hpair
  have hηm : AEMeasurable (fun x => quantumCurve γ (h x) (ξ x)) P := measurable_snd.comp_aemeasurable hpair.1
  have hηm' : AEMeasurable (fun x => quantumCurve γ (h' x) (ξ' x)) P :=
    measurable_snd.comp_aemeasurable (MoT.Pf.S17_N17_6.n17_6_pair γ hγ P h' ξ' hC' 0).1
  have hP := ae_Pw hγ
  filter_upwards [hae, ae_dec hγ hC, ae_dec hγ hC', ae_times hγ hC hηm _ hP, ae_times hγ hC' hηm' _ hP,
    MoT.Pf.S17_RerootAC.reroot_ac γ hγ P h ξ hC a _ hP, MoT.Pf.S17_RerootAC.reroot_ac γ hγ P h' ξ' hC' 0 _ hP,
    MoT.Pf.S19_N19_4bI.n19_4_walk γ hγ P h' ξ' hC', hA P h' ξ' hC'] with x hx hd hd' ht ht' hPa hP0 hwalk harc
  intro η e V f b hV hB i
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  set ρ := (r x)⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.2 hx.1
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have eη : η' = dilate (ρ : ℂ) (reroot η a) := by
    rw [hρdef, Complex.ofReal_inv]
    exact hx.2.2
  set T := aff (ρ : ℂ) (-((ρ : ℂ) * η.η a)) hρc with hTdef
  set g : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (ρ : ℂ) hρc).trans (Homeomorph.addRight (-((ρ : ℂ) * η.η a))) with hgdef
  have hgT : ∀ z, T (pt z) = pt (g z) := fun z => rfl
  have hval : ∀ s, η'.η s = g (η.η (a + s)) := fun s => by
    rw [eη]
    show (ρ : ℂ) * (η.η (a + s) - η.η a) = (ρ : ℂ) * η.η (a + s) + -((ρ : ℂ) * η.η a)
    ring
  have hTpt : ∀ s, T (pt (η.η (a + s))) = pt (η'.η s) := fun s => by rw [hgT, hval]
  have hTsym : T '' onSphere (win (halfImage η a e)) = onSphere (win (halfImage η' 0 e)) := by
    have hhalf : halfImage η' 0 e = g '' halfImage η a e := by
      have hfun : η'.η = fun s => g (η.η (a + s)) := funext hval
      have k1 : (fun s => a + s) '' Iic (0 : ℝ) = Iic a := by rw [image_const_add_Iic, add_zero]
      have k2 : (fun s => a + s) '' Ici (0 : ℝ) = Ici a := by rw [image_const_add_Ici, add_zero]
      cases e
      · show η'.η '' Iic 0 = g '' (η.η '' Iic a)
        rw [hfun, ← k1, image_image, image_image]
      · show η'.η '' Ici 0 = g '' (η.η '' Ici a)
        rw [hfun, ← k2, image_image, image_image]
    show T '' (pt '' interior (halfImage η a e)) = pt '' interior (halfImage η' 0 e)
    rw [hhalf, ← g.image_interior, image_image, image_image]
    exact image_congr fun z _ => hgT z
  have hV' : IsComp (onSphere (win (halfImage η' 0 e))) (T '' V) := by
    obtain ⟨z, hz, rfl⟩ := hV
    rw [← hTsym]
    exact ⟨T z, mem_image_of_mem _ hz, T.image_connectedComponentIn hz⟩
  obtain ⟨hpr, -, hdec⟩ := hd
  obtain ⟨hpr', -, -⟩ := hd'
  have hout : (outward η a e).map T = outward η' 0 e := by
    rw [outward_eq hpr, outward_eq hpr', map_univ]
    refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
    show T (MoT.Pf.S19_N19_U.outFun η a e u) = MoT.Pf.S19_N19_U.outFun η' 0 e u
    unfold MoT.Pf.S19_N19_U.outFun
    split_ifs
    · rw [zero_add, hTpt]
    · rfl
  have hne : (outward η a e).Nontrivial := by
    refine nontrivial_of_ne ?_
    rw [outward_eq hpr, IGBlueprint.Lib.N4_3Rep.start_ofRaw, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
    have k0 : outRaw η hpr a e 0 = pt (η.η a) := by
      rw [outRaw_lt hpr a e (by norm_num)]
      simp [η]
    have k1 : outRaw η hpr a e 1 = pole := by
      show MoT.Pf.S19_N19_U.outFun η a e ((1 : I) : ℝ) = pole
      rw [MoT.Pf.S19_N19_U.outFun, ite_eq_right (by norm_num)]
    rw [k0, k1]
    exact OnePoint.coe_ne_infty _
  obtain ⟨⟨x0, y0, hchart⟩, hstart, hfin, htrace, hmap⟩ := hB
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have hfcont : ContinuousOn f (closure half) := hchart.1.2
  have hcomp : ∀ α : Curve, α.trace ⊆ closure half → α.map (T ∘ f) = (α.map f).map T := fun α hα =>
    (IGBlueprint.Lib.N17_2Chart.map_map hcl isCompact_univ hα hfcont (mapsTo_univ _ _)
      T.continuous.continuousOn).symm
  have hB' : BlockChart (outward η' 0 e) (T '' V) (T ∘ f) b := by
    refine ⟨⟨_, _, chart_move hρc hchart⟩, hstart, hfin, htrace, ?_⟩
    rw [hcomp b htrace.subset, hmap, ← hout, block_move T hne V]
  -- the walks of the two curves
  have hwalk_eq : ∀ s : ℝ, Pw γ (clocked volume (reroot η (a + s))) → Pw γ (clocked volume (reroot η' s)) → ∀ j : Side,
      walk (γ ^ 2) η' s j = (walk (γ ^ 2) η (a + s) j).map T ∧
        (walk (γ ^ 2) η (a + s) j).Nontrivial ∧ (walk (γ ^ 2) η' s j).Nontrivial := by
    intro s p1 p2 j
    obtain ⟨C, κ, -, hmC, h0, hr, hcC⟩ := hdec (a + s)
    have er : reroot η' s = dilate (ρ : ℂ) (reroot η (a + s)) := by
      refine congrArg Contour.mk (funext fun v => ?_)
      show η'.η (s + v) - η'.η s = (ρ : ℂ) * (η.η (a + s + v) - η.η (a + s))
      rw [eη]
      show (ρ : ℂ) * (η.η (a + (s + v)) - η.η a) - (ρ : ℂ) * (η.η (a + s) - η.η a) = _
      rw [← add_assoc]
      ring
    have ec : clocked volume (reroot η' s) = Hb ρ (clocked volume (reroot η (a + s))) := by
      rw [er, hcC]
      exact clocked_dil hmC h0 hr hρ
    rw [ec] at p2
    have ew := walk_dil hρ p1 p2 j
    have w1 : walk (γ ^ 2) η (a + s) j =
        (rootWalk (γ ^ 2) j (clocked volume (reroot η (a + s)))).map (aff 1 (η.η (a + s)) one_ne_zero) := by
      rw [← translate_eq]
      rfl
    have w2 : walk (γ ^ 2) η' s j =
        (rootWalk (γ ^ 2) j (Hb ρ (clocked volume (reroot η (a + s))))).map (aff 1 (η'.η s) one_ne_zero) := by
      rw [← translate_eq, ← ec]
      rfl
    have eT : walk (γ ^ 2) η' s j = (walk (γ ^ 2) η (a + s) j).map T := by
      rw [w1, w2, ew, map_map, map_map]
      congr 1
      funext y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show aff 1 (η'.η s) one_ne_zero (dil (Real.log ρ) (pt z)) =
          T (aff 1 (η.η (a + s)) one_ne_zero (pt z))
        rw [dil_pt, Real.exp_log hρ, aff_pt, aff_pt, hgT, hval]
        show pt (1 * ((ρ : ℂ) * z) + ((ρ : ℂ) * η.η (a + s) + -((ρ : ℂ) * η.η a))) =
          pt ((ρ : ℂ) * (1 * z + η.η (a + s)) + -((ρ : ℂ) * η.η a))
        congr 1
        ring
    have hends : (rootWalk (γ ^ 2) j (clocked volume (reroot η (a + s)))).start ≠
        (rootWalk (γ ^ 2) j (clocked volume (reroot η (a + s)))).finish := by
      rw [(p1.2 j).1, (p1.2 j).2.1]
      exact OnePoint.coe_ne_infty _
    refine ⟨eT, ?_, ?_⟩
    · rw [w1]; exact nontrivial_map _ hends
    · rw [eT, w1, map_map]
      exact nontrivial_map ((aff 1 (η.η (a + s)) one_ne_zero).trans T) hends
  have hsign : ∀ q : ℝ → Prop, (∀ᵐ t : ℝ, q t) → ∀ a₀ : ℝ, ∀ᵐ s : ℝ, q (a₀ + e.sign * s) := by
    intro q hq a₀
    cases e
    · have := (Measure.measurePreserving_sub_left volume a₀).quasiMeasurePreserving.ae hq
      refine this.mono fun s hs => ?_
      have k : a₀ + Side.left.sign * s = a₀ - s := by simp [Side.sign, sub_eq_add_neg]
      rwa [k]
    · have := (measurePreserving_add_left volume a₀).quasiMeasurePreserving.ae hq
      refine this.mono fun s hs => ?_
      have k : a₀ + Side.right.sign * s = a₀ + s := by simp [Side.sign]
      rwa [k]
  have hbase := hwalk_eq 0 (by rw [add_zero]; exact hPa) hP0 i
  rw [add_zero] at hbase
  obtain ⟨τ, -, -, hW⟩ := hwalk e (T '' V) (T ∘ f) b hV' hB' i
  have hR := harc e (T '' V) (T ∘ f) b hV' hB' i
  have hs1 := hsign _ ht a
  have hs2 := hsign _ ht' 0
  filter_upwards [hW, hR, hs1, hs2] with s k1 k2 q1 q2
  rw [zero_add] at q2
  intro hs hmem u hu z hz hbz hfz
  have hmem' : pt (η'.η (e.sign * s)) ∈ T '' V := by
    rw [← hTpt]
    exact mem_image_of_mem _ hmem
  have hfz' : (T ∘ f) z = pt (η'.η (e.sign * s)) := by
    show T (f z) = _
    rw [hfz, hTpt]
  obtain ⟨-, -, hleast, -, α, -, -, htr, hαmap⟩ := k1 hs hmem' u hu z hz hbz hfz'
  have htr' : α.trace ⊆ closure half := (htr.trans inter_subset_left).trans
    ((image_mono (Icc_subset_Icc_right hu.2)).trans htrace.subset)
  have hαA := k2 hs hmem' u hu z hz hbz hfz' α htr' hαmap
  obtain ⟨eB, hn, hn'⟩ := hwalk_eq (e.sign * s) q1 q2 i
  obtain ⟨eB0, hn0, hn0'⟩ := hbase
  obtain ⟨m, hmL, hmp⟩ := tail_move T.symm hn' hn0' hleast
  have back : (walk (γ ^ 2) η' (e.sign * s) i).map T.symm = walk (γ ^ 2) η (a + e.sign * s) i := by
    rw [eB, map_symm]
  have back0 : (walk (γ ^ 2) η' 0 i).map T.symm = walk (γ ^ 2) η a i := by
    rw [eB0, map_symm]
  rw [back, back0] at hmL
  rw [back] at hmp
  refine ⟨α, hαA, htr', ?_⟩
  have hmerge : (walk (γ ^ 2) η (a + e.sign * s) i).merger (walk (γ ^ 2) η a i) = m :=
    (Classical.epsilon_spec (p := IsLeast ((walk (γ ^ 2) η (a + e.sign * s) i).tailPairs (walk (γ ^ 2) η a i)))
      ⟨m, hmL⟩).unique hmL
  show α.map f = (walk (γ ^ 2) η (a + e.sign * s) i).part 0
    ((walk (γ ^ 2) η (a + e.sign * s) i).merger (walk (γ ^ 2) η a i)).1
  rw [hmerge, hmp, ← hαmap, hcomp α htr', map_symm]

end MoT.Pf.S19_N5arc
