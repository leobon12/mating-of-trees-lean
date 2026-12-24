import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S26B
import MoT.S26DU

/-!
# 26.Tr11, part C: the tagged disk and the block of its bead

`disk_lift`: the timed disk of an interval and any lift of the curve which begins at `∞` differ by an affine chart. `entry_lift`: each block of a bead of the
future half, in the chart of any list, is such a lift with the ends exchanged. So the field of the tagged disk is the field of its block in an affine chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.SkB MoT.Pf.S24_N10
open MoT.S26B (Lift)
open MoT.S22C1 (occ op cl)

variable {γ : ℝ} {h : PlaneField} {η : Contour}

/-- As `S26DU.transition`, for a timed disk and a lift. -/
theorem disk_lift {a b : ℝ} {q : TDisk} (H : IsTimedDisk γ h η a b q) {G' : SphereMap} {g : HField} {β : ℝ → Sph}
    (L : Lift γ h η a b G' g β) (hβ : β a = pole) : ∃ c t : ℝ, 0 < c ∧ q.1 = chg γ hWin (chart c t) g := by
  obtain ⟨G, hG, hf, hc⟩ := H.chart
  obtain ⟨q', hq', -⟩ := L.path
  have hmem : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → a + (u : ℝ) ∈ Icc a b := fun u hu => ⟨le_add_of_nonneg_right u.2, by linarith⟩
  have hc' : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → G' (q' u) = pt (η.η (a + u)) := fun u hu => by rw [hq' u hu]; exact L.lift _ (hmem u hu)
  set U : Set ℂ := points (win (η.interval a b)) with hU
  have hG1 : Extended G half (pt '' U) := hG
  have hG1' : Extended G' half (pt '' U) := L.chart
  have hpole : pole ∉ pt '' U := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  obtain ⟨k', l'⟩ := S34J1.chart_local hG1'
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  have hvis : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ half → q' u = S (q.2 u) := by
    rintro u hu ⟨z, hz, e⟩
    have h1 : G' (q' u) = G' (pt (realMobius p m r s z)) := by
      rw [hc' u hu, ← hc u hu, ← e]
      show G (pt z) = _
      rw [l z hz, l' _ (hM z hz), hE hz]; rfl
    have h2 : pt (realMobius p m r s z) ∈ half := ⟨_, hM z hz, rfl⟩
    have h3 : q' u ∈ closure half := by rw [hq' u hu, ← L.onto]; exact mem_image_of_mem _ (hmem u hu)
    have h4 : q' u ∈ half := by
      by_contra hn
      exact Pf.S19_N19_U.chart_outside hG1' hpole h3 hn (h1 ▸ hG1'.1.2.2.1.mapsTo h2)
    rw [← e]
    exact (hG1'.1.2.2.1.injOn h4 h2 h1).trans (hS z hz).symm
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a ↔ u ≤ (b - a).toNNReal := fun u =>
    (Real.le_toNNReal_iff_coe_le (sub_pos.2 H.lt).le).symm
  have h0 : S pole = pole := by
    have h1 : leb {u : ℝ≥0 | u ≤ (b - a).toNNReal ∧ u ∉ {u | q.2 u ∈ half}} = 0 := by
      have h2 := H.bdry
      simp only [hle] at h2
      exact h2
    have h2 := S26DU.dense_times (Real.toNNReal_pos.2 (sub_pos.2 H.lt)) h1 (show (0 : ℝ≥0) ≤ _ from bot_le)
    have h3 : q' 0 = S (q.2 0) := closure_minimal (fun w hw => hvis w ((hle w).2 hw.2) hw.1)
      (isClosed_eq q'.continuous (S.continuous.comp q.2.continuous)) h2
    rw [hq' 0 (by simpa using H.lt.le), H.start, NNReal.coe_zero, add_zero, hβ] at h3
    exact h3.symm
  obtain ⟨c, t, hc0, hA⟩ := S26DU.affine_of_pole hdet hS h0
  refine ⟨c, t, hc0, ?_⟩
  have hAM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z = chart c t z := fun z hz =>
    OnePoint.coe_injective ((hS z hz).symm.trans (hA z hz))
  have hconf : Conf (localCoord G') hWin ⊤ := ⟨k'.1, k'.2.injOn, fun _ _ => trivial⟩
  have hE' : EqOn (localCoord G) (localCoord G' ∘ realMobius p m r s) (points hWin) := hE
  rw [← S34J1.chg_eqOn (γ := γ) (fun z hz => hAM z hz) g, hf, L.field, chg_comp γ hconf (S34J1.conf_mob hdet)]
  exact S03S2.chg_congr' γ hE' h

/-- The ends of the time interval, read in both ways. -/
theorem ends_eq {S : Set ℝ} {o d : ℝ} (ho : 0 ≤ o) (hod : o ≤ d) (hS : closure S = Icc o d) :
    ((sInf {u : ℝ≥0 | (u : ℝ) ∈ S} : ℝ≥0) : ℝ) = o ∧ ((sSup {u : ℝ≥0 | (u : ℝ) ∈ S} : ℝ≥0) : ℝ) = d := by
  have h0 : S ⊆ Icc o d := hS ▸ subset_closure
  have hne : S.Nonempty := closure_nonempty_iff.1 (hS ▸ nonempty_Icc.2 hod)
  have e : ((↑) : ℝ≥0 → ℝ) '' {u : ℝ≥0 | (u : ℝ) ∈ S} = S := by
    ext t
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun ht => ⟨⟨t, ho.trans (h0 ht).1⟩, ht, rfl⟩⟩
  rw [NNReal.coe_sInf, NNReal.coe_sSup, e]
  have h1 : IsGLB (closure S) o := hS ▸ isGLB_Icc hod
  have h2 : IsLUB (closure S) d := hS ▸ isLUB_Icc hod
  have h1' : IsGLB S o := by unfold IsGLB at h1 ⊢; rwa [lowerBounds_closure] at h1
  have h2' : IsLUB S d := by unfold IsLUB at h2 ⊢; rwa [upperBounds_closure] at h2
  exact ⟨h1'.csInf_eq hne, h2'.csSup_eq hne⟩

/-- **Every block of a bead is a lift**, `0` at the opening and `∞` at the closing time. -/
theorem entry_lift (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (V : Region) (p : Dec hWin 1) (a b : ℝ≥0), IsComp (onSphere (win (halfImage η 0 .right))) V → IsBlock γ (h x) (outward η 0 .right) V p →
        sInf {u : ℝ≥0 | pt (η.η u) ∈ V} = a → sSup {u : ℝ≥0 | pt (η.η u) ∈ V} = b →
        ∃ F β, Lift γ (h x) η a b F p.1 β ∧ β a = pt 0 ∧ β b = pole := by
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨hγ0, hγ.2⟩
  have hk : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  filter_upwards [S22C1.ae_half hγ' hC 0 .right, S26B.ae_half_fine hγ' hC 0 .right, MoT.S23BR.n23_T2 γ hγ' P h ξ hC] with x ⟨_, hL, hH⟩ ⟨r₀, ⟨V₀, h1, h2⟩, hfine⟩ hT
  intro η V p a b hV hp hinf hsup
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := h2 V hV
  obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hm
  -- the list with this block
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
  have hn : m ∈ occ r := by show (r m).isSome; rw [hrm]; rfl
  obtain ⟨t1, t2, t3⟩ := S22C1.read_times H.read hk hn
  have t4 := ends_eq (S := outPath η 0 .right ⁻¹' V₀ m) t1.le t2.le t3
  have e : {u : ℝ≥0 | (u : ℝ) ∈ outPath η 0 .right ⁻¹' V₀ m} = {u : ℝ≥0 | pt (η.η u) ∈ V₀ m} := by
    ext u; show outPath η 0 .right u ∈ V₀ m ↔ _; rw [S26B.out_eq]; rfl
  rw [e, hinf, hsup] at t4
  have hab : (a : ℝ) < b := by rw [t4.1, t4.2]; exact t2
  have hR := S26B.region_eq H hk hn a.2 t4.1.symm t4.2.symm (hT.1 a b hab).2.2.2.2.1 (hT.2 0).2.2.2.1
  -- the field is good, by the chart of the first list
  have hG : Sk03.AreaGood γ p.1 := by
    obtain ⟨F', _, B'⟩ := hL _ q hV (h1 _ _ _ hq).2.2
    have B := hB m l p hrm
    obtain ⟨_, _, c1⟩ := B.chart
    obtain ⟨_, _, c2⟩ := B'.chart
    have c1' : Extended (F m) half (pt '' points (win (η.interval a b))) := by
      have := c1.1; rw [← hR] at this; exact this
    have c2' : Extended F' half (pt '' points (win (η.interval a b))) := by
      have := c2.1; rw [← hR] at this; exact this
    obtain ⟨k, -⟩ := S34J1.chart_local c1'
    obtain ⟨k', -⟩ := S34J1.chart_local c2'
    obtain ⟨p1, m1, r1, s1, hdet, hE⟩ := S34J1.mob_between k' k
    have hconf : Conf (localCoord F') hWin ⊤ := ⟨k'.1, k'.2.injOn, fun _ _ => trivial⟩
    have hE' : EqOn (localCoord (F m)) (localCoord F' ∘ realMobius p1 m1 r1 s1) (points hWin) := hE
    have e2 : p.1 = chg γ hWin (realMobius p1 m1 r1 s1) q.1 := by
      rw [B.field, B'.field, chg_comp γ hconf (S34J1.conf_mob hdet)]
      exact S03S2.chg_congr' γ hE' _
    rw [e2]
    exact (S03A4.area_chart hγ' (hfine m l q hq).1.good (S34J1.conf_mob hdet)).1
  exact ⟨F m, β m, S26B.bead_lift H hk hrm hab t4.1.symm t4.2.symm hR hG⟩

/-- **The field of the tagged disk is that of its block**, up to the scale and an affine chart. -/
theorem tag_field (hγ : γ ∈ Ioo 0 2) {a b : ℝ} {F : SphereMap} {g : HField} {β : ℝ → Sph} (L : Lift γ h η a b F g β) (hb : β b = pole)
    {R : ℝ} (hR : 0 < R) {q : TDisk} (H : IsTimedDisk γ (scaleF γ R⁻¹ h) (turnC .left R⁻¹ η) (-(b / R ^ 2)) (-(a / R ^ 2)) q) :
    ∃ c t : ℝ, 0 < c ∧ q.1 = chg γ hWin (chart c t) (shift g (2 / γ * Real.log R⁻¹)) := by
  have L' := L.turn hγ .left (inv_pos.2 hR)
  have e1 : Side.select .left (-(R⁻¹ ^ 2 * b)) (R⁻¹ ^ 2 * a) = -(b / R ^ 2) := by show -(R⁻¹ ^ 2 * b) = _; field_simp
  have e2 : Side.select .left (-(R⁻¹ ^ 2 * a)) (R⁻¹ ^ 2 * b) = -(a / R ^ 2) := by show -(R⁻¹ ^ 2 * a) = _; field_simp
  rw [e1, e2] at L'
  refine disk_lift H L' ?_
  show β (-1 * -(b / R ^ 2) / R⁻¹ ^ 2) = pole
  rw [show -1 * -(b / R ^ 2) / R⁻¹ ^ 2 = b by field_simp, hb]

end MoT.S26TR11
