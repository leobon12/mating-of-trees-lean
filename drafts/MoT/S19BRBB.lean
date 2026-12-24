import MoT.S19BRBA
import MoT.SfcCone
import MoT.SkBDef

/-!
# 19.N19.7, part B: the net lengths of three walks add up

`tail_later`: if two curves run together from the times `a`, `c` on, then from each later time of the second one on. `netLen_tail`: the net length is read at
every common tail, not only at the merger. `increment_sub`: for three good times the increments are differences.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRB

open MoT.Sfc IGBlueprint.Lib

variable {γ : ℝ} {h : PlaneField} {A B C : Curve}

/-- The clock of a tail: the curve `A.part a 1` read by the time of `A`. -/
theorem tail_clock (A : Curve) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a 1) ∧ MonotoneOn φ (Icc a 1) ∧ φ a = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc a 1, (A.part a 1).run (φ t) = A.run t := by
  have hd : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun s => A.run (a + (1 - a) * s))
    ((N60_4Fin.run_cont A).comp (by fun_prop)).continuousOn
  have hm : MapsTo (fun t => (t - a) / (1 - a)) (Icc a 1) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  refine ⟨fun t => φ ((t - a) / (1 - a)), hφ.toClk.cont.comp (by fun_prop) hm, fun s hs t ht hst => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact hφ.mono (hm hs) (hm ht) (div_le_div_of_nonneg_right (by linarith) hd.le)
  · show φ ((a - a) / (1 - a)) = 0
    rw [sub_self, zero_div]; exact hφ.toClk.zero
  · show φ ((1 - a) / (1 - a)) = 1
    rw [div_self hd.ne']; exact hφ.toClk.one
  · have h1 := hφ.run _ (hm ht)
    show (Curve.ofFun fun s => A.run (a + (1 - a) * s)).run (φ ((t - a) / (1 - a))) = _
    rw [h1]
    show A.run (a + (1 - a) * ((t - a) / (1 - a))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- **A later common tail.** -/
theorem tail_later (hC : C.times pole = {1}) {a c d : ℝ} (hp : (a, c) ∈ A.tailPairs C) (hcd : c ≤ d) (hd : d < 1) :
    ∃ a' ≥ a, (a', d) ∈ A.tailPairs C := by
  obtain ⟨ha, hc, he⟩ := hp
  have ha : a ∈ Ioo (0 : ℝ) 1 := ha
  have hc : c ∈ Ioo (0 : ℝ) 1 := hc
  have he : A.part a 1 = C.part c 1 := he
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := tail_clock A ha
  obtain ⟨ψ, g1, g2, g3, g4, g5⟩ := tail_clock C hc
  have hdm : d ∈ Icc c 1 := ⟨hcd, hd.le⟩
  have h1m : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have hψ : ψ d ∈ Icc (φ a) (φ 1) := by
    rw [f3, f4, ← g3, ← g4]
    exact ⟨g2 ⟨le_rfl, hc.2.le⟩ hdm hcd, g2 hdm h1m hd.le⟩
  obtain ⟨a', ha', e1⟩ := intermediate_value_Icc ha.2.le f1 hψ
  have e2 : A.run a' = C.run d := by rw [← f5 a' ha', e1, he, g5 d hdm]
  have e3 : A.run 1 = C.run 1 := by rw [← f5 1 ⟨ha.2.le, le_rfl⟩, f4, he, ← g5 1 h1m, g4]
  have hC1 : C.run 1 = pole := (hC.ge rfl : (1 : ℝ) ∈ C.times pole).2
  have hlt : a' < 1 := lt_of_le_of_ne ha'.2 fun h => by
    have h1 : d ∈ C.times pole := ⟨⟨hc.1.le.trans hcd, hd.le⟩, by rw [← e2, h, e3, hC1]⟩
    rw [hC] at h1
    exact hd.ne h1
  refine ⟨a', ha'.1, ⟨ha.1.trans_le ha'.1, hlt⟩, ⟨hc.1.trans_le hcd, hd⟩, ?_⟩
  have k1 := N47_2Fin.part_of (d := A.part a 1) (G := A.run) (σ := φ) hlt.le (f1.mono (Icc_subset_Icc_left ha'.1))
    (f2.mono (Icc_subset_Icc_left ha'.1)) fun t ht => f5 t ⟨ha'.1.trans ht.1, ht.2⟩
  have k2 := N47_2Fin.part_of (d := C.part c 1) (G := C.run) (σ := ψ) hd.le (g1.mono (Icc_subset_Icc_left hcd))
    (g2.mono (Icc_subset_Icc_left hcd)) fun t ht => g5 t ⟨hcd.trans ht.1, ht.2⟩
  rw [f4, e1, he] at k1
  rw [g4] at k2
  show A.part a' 1 = C.part d 1
  exact k1.symm.trans k2

theorem ne_of_least {m : ℝ × ℝ} (hm : IsLeast (A.tailPairs B) m) : A ≠ B := by
  rintro rfl
  have h1 : m.1 ∈ Ioo (0 : ℝ) 1 := hm.1.1
  have h2 : m.1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2, h1.1]⟩
  have h3 := (hm.2 (⟨h2, h2, rfl⟩ : (m.1 / 2, m.1 / 2) ∈ A.tailPairs A)).1
  have h3 : m.1 ≤ m.1 / 2 := h3
  linarith [h1.1]

theorem icc_split {ν : Measure ℝ} (h0 : ∀ a, ν {a} = 0) (hf : ∀ b < 1, ν (Iic b) < ⊤) {m p : ℝ} (hm : 0 ≤ m) (hmp : m ≤ p) (hp : p < 1) :
    (ν (Icc 0 p)).toReal = (ν (Icc 0 m)).toReal + (ν (Icc m p)).toReal := by
  have h1 : ν (Icc m p) = ν (Ioc m p) := by
    refine le_antisymm ?_ (measure_mono Ioc_subset_Icc_self)
    rw [← Ioc_insert_left hmp, insert_eq]
    exact (measure_union_le _ _).trans (by rw [h0, zero_add])
  have hfin : ∀ S ⊆ Iic p, ν S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt (hf p hp)).ne
  rw [h1, ← ENNReal.toReal_add (hfin _ fun x hx => hx.2.trans hmp) (hfin _ fun x hx => hx.2),
    ← measure_union (Set.disjoint_left.2 fun x hx hy => hy.1.not_ge hx.2) measurableSet_Ioc, Icc_union_Ioc_eq_Icc hm hmp]

variable {c : Contour} {S : Set ℝ}

/-- The net length read at any common tail. -/
theorem netLen_tail (hG : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) {p : ℝ × ℝ}
    (hp : p ∈ (walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i)) :
    netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) =
      (wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 p.1)).toReal - (wallLen γ h (walk (γ ^ 2) c t i) (Icc 0 p.2)).toReal := by
  have hm := hG.merge s hs t ht hst i
  have h1 := hG.tails s hs t ht hst i p hp
  obtain ⟨-, a2, -, a4, -⟩ := hG.common s hs i
  obtain ⟨-, b2, -, b4, -⟩ := hG.common t ht i
  have hle := hm.2 hp
  have hm1 := hm.1.1
  have hm2 := hm.1.2.1
  unfold netLen
  rw [ite_eq_right (ne_of_least hm), icc_split a2 a4 hm1.1.le hle.1 hp.1.2, icc_split b2 b4 hm2.1.le hle.2 hp.2.1.2]
  rw [h1]
  ring

/-- **Three walks**: the net lengths add up. -/
theorem netLen_sub (hG : GoodWalks γ h c S) {s t r : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hr : r ∈ S) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (i : Side) :
    netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) =
      netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c r i) - netLen γ h (walk (γ ^ 2) c t i) (walk (γ ^ 2) c r i) := by
  have hC := (hG.ends r hr i).2.2
  have m1 := (hG.merge s hs r hr hsr i).1
  have m2 := (hG.merge t ht r hr htr i).1
  obtain ⟨d, k1, k2, hd1⟩ : ∃ d, ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c r i)).2 ≤ d ∧
      ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c r i)).2 ≤ d ∧ d < 1 := ⟨_, le_max_left _ _, le_max_right _ _, max_lt m1.2.1.2 m2.2.1.2⟩
  obtain ⟨a, -, ha⟩ := tail_later hC m1 k1 hd1
  obtain ⟨b, -, hb⟩ := tail_later hC m2 k2 hd1
  have hab : (a, b) ∈ (walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i) := ⟨ha.1, hb.1, ha.2.2.trans hb.2.2.symm⟩
  rw [netLen_tail hG hs ht hst i hab, netLen_tail hG hs hr hsr i ha, netLen_tail hG ht hr htr i hb]
  ring

theorem increment_sub (hG : GoodWalks γ h c S) {s t r : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hr : r ∈ S) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (i : Side) : increment γ h c i t s = increment γ h c i r s - increment γ h c i r t :=
  netLen_sub hG hs ht hr hst hsr htr i

/-- A curve whose intervals have positive length, with null repetitions, is constant on no interval. -/
theorem nonconst {X : Curve} {ν : Measure ℝ} (h1 : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    (h2 : ν {a ∈ unitInterval | X.run a ∈ X.multiple} = 0) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, X.run c ≠ X.run a := by
  by_contra hn
  push Not at hn
  refine (h1 a b ha hab hb).ne' (measure_mono_null (fun t ht => ?_) h2)
  have hin : ∀ {c}, c ∈ Icc a b → c ∈ unitInterval := fun hc => ⟨ha.trans hc.1, hc.2.trans hb⟩
  refine ⟨hin ⟨ht.1.le, ht.2.le⟩, ?_⟩
  show 1 < (X.times _).encard
  refine Set.one_lt_encard_iff.2 ⟨a, b, ⟨hin ⟨le_rfl, hab.le⟩, ?_⟩, ⟨hin ⟨hab.le, le_rfl⟩, ?_⟩, hab.ne⟩
  · exact (hn t ⟨ht.1.le, ht.2.le⟩).symm
  · rw [hn b ⟨hab.le, le_rfl⟩, hn t ⟨ht.1.le, ht.2.le⟩]

theorem wk_of (hG : GoodWalks γ h c S) {t : ℝ} (ht : t ∈ S) (i : Side) : Wk γ h (walk (γ ^ 2) c t i) where
  pole := ⟨1, ⟨zero_le_one, le_rfl⟩, (hG.ends t ht i).2.1⟩
  move := nonconst (hG.common t ht i).2.2.1 (hG.simple t ht i)
  len := (hG.common t ht i).1

/-- **The increments under an affine map**: if the walks of `c'` at the times `s'`, `t'` are the images of the good walks of `c` at `s`, `t`. -/
theorem increment_af {a b : ℂ} (ha : a ≠ 0) (hG : GoodWalks γ h c S) {s t s' t' : ℝ} (hs : s ∈ S) (ht : t ∈ S) {c' : Contour} (i : Side)
    (h1 : walk (γ ^ 2) c' s' i = (walk (γ ^ 2) c s i).map (af a b)) (h2 : walk (γ ^ 2) c' t' i = (walk (γ ^ 2) c t i).map (af a b)) :
    increment γ (chg γ ⊤ (fn a⁻¹ (ib a b)) h) c' i s' t' = increment γ h c i s t := by
  unfold increment
  rw [h1, h2]
  exact netLen_af ha h (wk_of hG ht i) (wk_of hG hs i) fun hne => hG.merge t ht s hs (fun e => hne (by rw [e])) i

/-- **The increments for the field moved by a constant.** -/
theorem increment_shift (hG : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (i : Side) (b : ℝ) :
    increment γ (shift h b) c i s t = Real.exp (γ * b / 2) * increment γ h c i s t := by
  have key : ∀ r ∈ S, ∀ X : Set ℝ, (wallLen γ (shift h b) (walk (γ ^ 2) c r i) X).toReal =
      Real.exp (γ * b / 2) * (wallLen γ h (walk (γ ^ 2) c r i) X).toReal := fun r hr X => by
    have h1 := wallLen_eq (hG.weyl (fun _ => b) contDiff_const r hr i)
    rw [show shift h b = h + regular ⊤ fun _ => b from rfl, h1, withDensity_const, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2; ring
  unfold increment netLen
  split_ifs with h1
  · rw [mul_zero]
  · rw [key t ht, key s hs, mul_sub]

end MoT.S19BRB
