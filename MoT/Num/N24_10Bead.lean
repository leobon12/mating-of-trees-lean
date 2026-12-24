import MoT.Num.N24_10Def
import MoT.S26TR11D
import MoT.S25BRCB
import IGBlueprint.Lib.N17_2Rev

/-!
# 24.10: the timed curve in one bead

`entry_fill`: almost surely each block of a bead of the right half of the space-filling curve is a lift of the curve to the half-plane, and the filling of the block
is the timed curve of the lift, read on the unit interval. `two_lifts`: two lifts of one time interval with the ends `0` and `∞` differ by a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.SkB
open MoT.S26B (Lift)
open MoT.S26TR11 (ends_eq)

variable {γ : ℝ} {h : PlaneField} {η : Contour}

/-- The statement of `MoT.S26TR11.entry_lift` together with the filling: the filling of the block is the timed curve of the lift. -/
theorem entry_fill (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (V : Region) (p : Dec hWin 1) (a b : ℝ≥0), IsComp (onSphere (win (halfImage η 0 .right))) V → IsBlock γ (h x) (outward η 0 .right) V p →
        sInf {u : ℝ≥0 | pt (η.η u) ∈ V} = a → sSup {u : ℝ≥0 | pt (η.η u) ∈ V} = b →
        ∃ F β, Lift γ (h x) η a b F p.1 β ∧ β a = pt 0 ∧ β b = pole ∧ p.2 0 = Curve.ofFun fun s => β (a + s * ((b : ℝ) - a)) := by
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨hγ0, hγ.2⟩
  have hk : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  filter_upwards [S22C1.ae_half hγ' hC 0 .right, S26TR11.entry_lift hγ hC, S26B.ae_half_fine hγ' hC 0 .right, MoT.S23BR.n23_T2 γ hγ' P h ξ hC]
    with x ⟨_, hL, hH⟩ hent ⟨r₀, ⟨V₀, h1, h2⟩, hfine⟩ hT
  intro η V p a b hV hp hinf hsup
  obtain ⟨_, _, hG0, -, -⟩ := hent V p a b hV hp hinf hsup
  have hG := hG0.good
  clear hG0
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := h2 V hV
  obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hm
  set r : RawChain (Dec hWin 1) := Function.update r₀ m (some (l, p)) with hr
  have hrm : r m = some (l, p) := Function.update_self _ _ _
  have hrn : ∀ n, n ≠ m → r n = r₀ n := fun n hn => Function.update_of_ne hn _ _
  have h1' : ∀ n l' p', r n = some (l', p') → l' = (outward η 0 .right).firstIn (V₀ n) ∧ IsComp (onSphere (win (halfImage η 0 .right))) (V₀ n) ∧
      IsBlock γ (h x) (outward η 0 .right) (V₀ n) p' := fun n l' p' hn => by
    by_cases hnm : n = m
    · subst hnm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj (hrm.symm.trans hn))
      exact ⟨(h1 _ _ _ hq).2.1, hV, hp⟩
    · rw [hrn n hnm] at hn
      exact ⟨(h1 _ _ _ hn).2.1, (h1 _ _ _ hn).1, (h1 _ _ _ hn).2.2⟩
  have hsome : ∀ n, (r n).isSome ↔ (r₀ n).isSome := fun n => by
    by_cases hnm : n = m
    · subst hnm; simp [hrm, hq]
    · rw [hrn n hnm]
  have key : ∀ n, ∃ (F : SphereMap) (β : ℝ → Sph), ∀ l' p', r n = some (l', p') → BeadLift γ (h x) η 0 .right (V₀ n) p' F β := by
    intro n
    rcases hn : r n with _ | ⟨l', p'⟩
    · exact ⟨id, fun _ => pole, fun l p h => by simp at h⟩
    · obtain ⟨F, β, H⟩ := hL (V₀ n) p' (h1' n l' p' hn).2.1 (h1' n l' p' hn).2.2
      refine ⟨F, β, fun l'' p'' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
      exact H
  choose F β hB using key
  have hl : HalfLift γ (h x) η 0 .right r V₀ F β := ⟨fun n l' p' hn => ⟨(h1' n l' p' hn).1, hB n l' p' hn⟩, fun U hU => by
    simp only [hsome]; exact h2 U hU⟩
  have H := hH _ _ _ _ hl
  have hms : (r m).isSome := by rw [hrm]; rfl
  have hn : m ∈ S22C1.occ r := hms
  obtain ⟨t1, t2, t3⟩ := S22C1.read_times H.read hk hn
  have t4 := ends_eq (S := outPath η 0 .right ⁻¹' V₀ m) t1.le t2.le t3
  have e : {u : ℝ≥0 | (u : ℝ) ∈ outPath η 0 .right ⁻¹' V₀ m} = {u : ℝ≥0 | pt (η.η u) ∈ V₀ m} := by
    ext u; show outPath η 0 .right u ∈ V₀ m ↔ _; rw [S26B.out_eq]; rfl
  rw [e, hinf, hsup] at t4
  have hab : (a : ℝ) < b := by rw [t4.1, t4.2]; exact t2
  have hR := S26B.region_eq H hk hn a.2 t4.1.symm t4.2.symm (hT.1 a b hab).2.2.2.2.1 (hT.2 0).2.2.2.1
  obtain ⟨L, hA, hB'⟩ := S26B.bead_lift H hk hrm hab t4.1.symm t4.2.symm hR hG
  refine ⟨F m, β m, L, hA, hB', ?_⟩
  -- the curve of the list, constant outside its interval
  have ht : beadTimes η 0 .right (V₀ m) = Icc (a : ℝ) b := by rw [t3, t4.1, t4.2]
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (a : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (b : ℝ) := ⟨_, rfl⟩
  rw [← ho, ← hc] at ht L hab
  rw [← ho] at hA ⊢
  rw [← hc] at hB' ⊢
  set g : ℝ → Sph := fun u => β m (max o (min c u)) with hg
  have hcl : ∀ u : ℝ, max o (min c u) ∈ Icc o c := fun u => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hgc : Continuous g := L.cont.comp_continuous (by fun_prop) hcl
  have hge : ∀ u ∈ Icc o c, g u = β m u := fun u hu => by simp only [hg, min_eq_right hu.2, max_eq_right hu.1]
  have hb := hB m l p hrm
  have hfill : p.2 0 = Curve.ofFun fun s => g (o + s * (c - o)) := by
    refine S25BRC.fill_eq hab hgc (by rw [hge o ⟨le_rfl, hab.le⟩, hA]; exact hb.start) (by rw [hge c ⟨hab.le, le_rfl⟩, hB']; exact hb.finish) ?_
    obtain ⟨τ, u1, u2, u3, u4⟩ := H.read.untimed m l p hrm
    rw [ht, interior_Icc] at u3
    exact ⟨τ, u1, u2, u3, fun s hs => by rw [u4 s hs, hge _ (Ioo_subset_Icc_self (u3 ▸ mem_image_of_mem τ hs))]⟩
  rw [hfill]
  have hd : 0 < c - o := sub_pos.2 hab
  exact N6_3.ofFun_congr fun s hs => hge _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

/-! ### Uniqueness -/

/-- A subset of an interval whose complement has length `0` is dense. -/
theorem dense_good {A B : ℝ} (hAB : A < B) {G : Set ℝ} (h0 : volume {u | u ∈ Icc A B ∧ u ∉ G} = 0) : Icc A B ⊆ closure (Icc A B ∩ G) := by
  refine (closure_Ioo hAB.ne).symm.subset.trans (closure_minimal (fun w hw => ?_) isClosed_closure)
  refine mem_closure_iff.2 fun V hV hwV => ?_
  by_contra hne
  have h1 : V ∩ Ioo A B ⊆ {u | u ∈ Icc A B ∧ u ∉ G} := fun u hu =>
    ⟨Ioo_subset_Icc_self hu.2, fun hG => hne ⟨u, hu.1, Ioo_subset_Icc_self hu.2, hG⟩⟩
  exact ((hV.inter isOpen_Ioo).measure_pos volume ⟨w, hwV, hw⟩).ne' (measure_mono_null h1 h0)

/-- **Two lifts of one time interval** with the ends `0` and `∞` differ by a dilation. -/
theorem two_lifts {A B : ℝ} {F F' : SphereMap} {k k' : HField} {β β' : ℝ → Sph} (L : Lift γ h η A B F k β) (L' : Lift γ h η A B F' k' β')
    (h0 : β A = pt 0) (h1 : β B = pole) (h0' : β' A = pt 0) (h1' : β' B = pole) :
    ∃ c : ℝ, 0 < c ∧ k = chg γ hWin (mulChart (c : ℂ)) k' ∧ ∀ u ∈ Icc A B, β' u = dilation c (β u) := by
  have hpole : pole ∉ pt '' points (win (η.interval A B)) := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hG1 : Extended F half (pt '' points (win (η.interval A B))) := L.chart
  have hG1' : Extended F' half (pt '' points (win (η.interval A B))) := L'.chart
  obtain ⟨κ, l⟩ := S34J1.chart_local hG1
  obtain ⟨κ', l'⟩ := S34J1.chart_local hG1'
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between κ' κ
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  have hvis : ∀ u ∈ Icc A B, β u ∈ half → β' u = S (β u) := by
    rintro u hu ⟨z, hz, e⟩
    have e1 : F' (β' u) = F' (pt (realMobius p m r s z)) := by
      rw [L'.lift u hu, ← L.lift u hu, ← e]
      show F (pt z) = _
      rw [l z hz, l' _ (hM z hz), hE hz]; rfl
    have e2 : pt (realMobius p m r s z) ∈ half := ⟨_, hM z hz, rfl⟩
    have e3 : β' u ∈ closure half := by rw [← L'.onto]; exact mem_image_of_mem _ hu
    have e4 : β' u ∈ half := by
      by_contra hn
      exact Pf.S19_N19_U.chart_outside hG1' hpole e3 hn (e1 ▸ hG1'.1.2.2.1.mapsTo e2)
    rw [← e]
    exact (hG1'.1.2.2.1.injOn e4 e2 e1).trans (hS z hz).symm
  have hall : ∀ u ∈ Icc A B, β' u = S (β u) := by
    have hcl : IsClosed (Icc A B ∩ {u | β' u = S (β u)}) := by
      have h2 : ContinuousOn (fun u => (β' u, S (β u))) (Icc A B) := L'.cont.prodMk (S.continuous.comp_continuousOn L.cont)
      exact h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    intro u hu
    have h3 := closure_minimal (t := Icc A B ∩ {u | β' u = S (β u)}) (s := Icc A B ∩ {u | β u ∈ half}) (fun w hw => ⟨hw.1, hvis w hw.1 hw.2⟩) hcl
    exact (h3 (dense_good L.lt (G := {u | β u ∈ half}) L.bdry hu)).2
  have hSp : S pole = pole := by
    have := hall B ⟨L.lt.le, le_rfl⟩
    rw [h1, h1'] at this; exact this.symm
  obtain ⟨c, t, hc0, hA⟩ := S26DU.affine_of_pole hdet hS hSp
  have hTc : Continuous fun x => translate (t : ℂ) (dilation c x) := (N5_2.continuous_translate _).comp (N17_2Rev.continuous_dilation hc0)
  have hST : ∀ x ∈ closure half, S x = translate (t : ℂ) (dilation c x) := by
    refine fun x hx => closure_minimal (s := half) (t := {x | S x = translate (t : ℂ) (dilation c x)}) ?_ (isClosed_eq S.continuous hTc) hx
    rintro _ ⟨z, hz, rfl⟩
    exact hA z hz
  have hcl : ∀ u ∈ Icc A B, β u ∈ closure half := fun u hu => by rw [← L.onto]; exact mem_image_of_mem _ hu
  have ht : t = 0 := by
    have h2 := hall A ⟨le_rfl, L.lt.le⟩
    rw [hST _ (hcl A ⟨le_rfl, L.lt.le⟩), h0, h0'] at h2
    have h3 : (0 : ℂ) = (c : ℂ) * 0 + t := OnePoint.coe_injective h2
    rw [mul_zero, zero_add] at h3
    exact_mod_cast h3.symm
  subst ht
  refine ⟨c, hc0, ?_, fun u hu => ?_⟩
  · have hAM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z = mulChart (c : ℂ) z := fun z hz => by
      have := OnePoint.coe_injective ((hS z hz).symm.trans (hA z hz))
      rw [this]; simp [MoT.Pf.S24_N10.chart, mulChart]
    have hconf : Conf (localCoord F') hWin ⊤ := ⟨κ'.1, κ'.2.injOn, fun _ _ => trivial⟩
    have hE' : EqOn (localCoord F) (localCoord F' ∘ realMobius p m r s) (points hWin) := hE
    rw [← S34J1.chg_eqOn (γ := γ) (fun z hz => hAM z hz) k', L'.field, chg_comp γ hconf (S34J1.conf_mob hdet), L.field]
    exact S03S2.chg_congr' γ hE' h
  · rw [hall u hu, hST _ (hcl u hu)]
    induction β u using OnePoint.rec with
    | infty => rfl
    | coe z => show pt ((c : ℂ) * z + ((0 : ℝ) : ℂ)) = pt ((c : ℂ) * z); simp

end MoT.Num.N24_10
