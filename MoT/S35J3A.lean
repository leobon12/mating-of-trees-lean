import IGBlueprint.Lib.N78_MxdFol
import MoT.S35J3Def
import MoT.S29N0E

/-!
# Piece 35.J3, part A: the chord and its disks under a dilation

`scaled`: the chord `s c` in capacity time is the dilated chord, times multiplied by `s²`. From it: components, closing times, disks with their
sweep and their fields, the cut at a capacity time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S35J3

open Zip
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {s : ℝ≥0} {x x' : HField × Curve} {a b : Stage} {c : Curve} {U : Set ℂ} {e : Side}

/-! ### The dilation of the surface -/

theorem exists_dl (h : deco γ x' = deco γ x) : ∃ s : ℝ≥0, 0 < s ∧ x' = dl γ s x := by
  obtain ⟨a, ha, h1⟩ := (DBead.mk_eq_iff γ _ _).1 h.symm
  refine ⟨⟨a⁻¹, (inv_pos.2 ha).le⟩, NNReal.coe_pos.1 (inv_pos.2 ha), Prod.ext ?_ ?_⟩
  · have := congrArg Prod.fst h1
    show x'.1 = chg γ hWin (mulChart ((a⁻¹⁻¹ : ℝ) : ℂ)) x.1
    rw [inv_inv]; exact this
  · have := congrFun (congrArg Prod.snd h1) 0
    refine this.trans ?_
    show x.2.map (atInfinity (mulChart (a : ℂ)⁻¹)) = x.2.map (atInfinity (mulChart ((a⁻¹ : ℝ) : ℂ)))
    rw [Complex.ofReal_inv]

theorem deco_dl (hs : 0 < s) (x : HField × Curve) : deco γ (dl γ s x) = deco γ x := by
  refine ((DBead.mk_eq_iff γ (x.1, fun _ => x.2) ((dl γ s x).1, fun _ => (dl γ s x).2)).2
    ⟨(s : ℝ)⁻¹, inv_pos.2 hs, Prod.ext rfl (funext fun _ => ?_)⟩).symm
  show x.2.map (atInfinity (mulChart ((s : ℝ) : ℂ))) = x.2.map (atInfinity (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)⁻¹))
  rw [Complex.ofReal_inv, inv_inv]

theorem ne (hs : 0 < s) : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (NNReal.coe_pos.2 hs).ne'

theorem dil_dil (hs : 0 < s) (z : Sph) : dilation (s⁻¹ : ℝ≥0) (dilation s z) = z := by
  have := Lib.PocketExist.dilation_inv (a := (s : ℝ)⁻¹) (inv_pos.2 hs) z
  rwa [inv_inv] at this

theorem dl_dl (hs : 0 < s) (x : HField × Curve) : dl γ s⁻¹ (dl γ s x) = x := by
  refine Prod.ext ?_ ?_
  · show chg γ hWin (mulChart ((((s⁻¹ : ℝ≥0) : ℝ)⁻¹ : ℝ) : ℂ)) (chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) x.1) = x.1
    rw [chg_comp γ (conf_mul_half (inv_pos.2 (NNReal.coe_pos.2 hs))) (conf_mul_half (inv_pos.2 (NNReal.coe_pos.2 (inv_pos.2 hs))))]
    convert chg_id γ x.1 using 2
    funext z
    show (((s : ℝ)⁻¹ : ℝ) : ℂ) * ((((s⁻¹ : ℝ≥0) : ℝ)⁻¹ : ℝ) * z) = z
    rw [NNReal.coe_inv, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (NNReal.coe_pos.2 hs).ne', Complex.ofReal_one, one_mul]
  · show (x.2.map (dilation s)).map (dilation (s⁻¹ : ℝ≥0)) = x.2
    exact Lib.N78_Mxd.map_cancel (Lib.N17_2Rev.continuous_dilation hs) (Lib.N17_2Rev.continuous_dilation (inv_pos.2 hs)) (dil_dil hs) _

/-! ### The chord in capacity time -/

/-- The stage without marks. -/
def clr (a : Stage) : Stage := { a with V := fun _ _ _ => 0 }

theorem clr_drives (h : Drives a c) : Drives (clr a) c := ⟨h.gen, h.life, h.cont, h.zero, h.path⟩

theorem clr_good (h : Drives a c) : clr a ∈ Lib.StrongMarkov.GoodSt := ⟨h.gen, h.life, ⟨h.cont, fun _ _ => continuous_const⟩, h.zero⟩

/-- **The dilated chord in capacity time is the dilated chord.** -/
theorem scaled (hs : 0 < s) (ha : Drives a c) (hb : Drives b (c.map (dilation s))) :
    Scaled s a b ∧ ∀ t, b.liftedFuture (s ^ 2 * t) = (a.liftedFuture t).map (dilation s) := by
  have g1 := clr_good ha
  have g2 := clr_good hb
  have h : Scaled s (clr a) (clr b) := Lib.N50_2Fin.LastZ.scaled_good hs g1 g2 ((clr_drives hb).path.trans (by rw [(clr_drives ha).path]))
  refine ⟨⟨h.life, h.eta, h.W⟩, fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [mul_zero, liftedFuture_zero ha, liftedFuture_zero hb]
  · rw [((clr_drives hb).unique hb _).2.2.symm, ((clr_drives ha).unique ha _).2.2.symm]
    exact Lib.N50_2Fin.LastZ.fut_scaled hs g1 g2 h (pos_iff_ne_zero.2 ht)

theorem drives_dl (hs : 0 < s) (ha : Drives a c) : ∃ b, Drives b (c.map (dilation s)) := by
  have g := Lib.N50_2Fin.LastZ.sdil_good (Lib.N50_2Fin.LastZ.sq_ne hs) (clr_good ha)
  exact ⟨_, g.1, g.2.1, g.2.2.1.1, g.2.2.2, (Lib.N50_2Fin.LastZ.sdil_path hs (clr_good ha)).trans (by rw [(clr_drives ha).path])⟩

theorem inv_scaled (hs : 0 < s) (h : Scaled s a b) : Scaled s⁻¹ b a := by
  have e : ∀ t : ℝ≥0, s ^ 2 * (s⁻¹ ^ 2 * t) = t := fun t => by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [h.life, ← mul_assoc, ← mul_pow, ← ENNReal.coe_mul, inv_mul_cancel₀ hs.ne', ENNReal.coe_one, one_pow, one_mul]
  · conv_rhs => rw [← e t, h.eta, ← mul_assoc]
    have : ((s⁻¹ : ℝ≥0) : ℂ) * (s : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hs.ne'
    rw [this, one_mul]
  · conv_rhs => rw [← e t, h.W, ← mul_assoc]
    have : ((s⁻¹ : ℝ≥0) : ℝ) * (s : ℝ) = 1 := by exact_mod_cast inv_mul_cancel₀ hs.ne'
    rw [this, one_mul]

/-! ### The cut -/

theorem unzip_dl (hs : 0 < s) (hb : Drives b c) (h : Scaled s a b) (t : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    b.unzip (s ^ 2 * t) (((s : ℝ) : ℂ) * z) = ((s : ℝ) : ℂ) * a.unzip t z := by
  have hs' : (0 : ℝ) < s := hs
  have e : (fun r => b.toDrive.realDriver ((s : ℝ) ^ 2 * r) / s) = a.toDrive.realDriver := funext fun r => by
    have h1 : b.toDrive.realDriver ((s : ℝ) ^ 2 * r) = s * a.toDrive.realDriver r := by
      show b.W ((s : ℝ) ^ 2 * r).toNNReal = s * a.W r.toNNReal
      rw [Real.toNNReal_mul (by positivity), ← h.W]
      congr 2
      exact NNReal.eq (by simp)
    rw [h1, mul_div_cancel_left₀ _ hs'.ne']
  have h2 := QuantumZipper.RS.fwdMapInv_scale (W := b.toDrive.realDriver) (S29N0.drv_cont hb) (S29N0.drv_zero hb) hs' t.2 hz
  rw [e] at h2
  show QuantumZipper.fwdMapInv b.toDrive.realDriver ((s ^ 2 * t : ℝ≥0) : ℝ) _ = _ * QuantumZipper.fwdMapInv a.toDrive.realDriver t z
  rw [show QuantumZipper.fwdMapInv a.toDrive.realDriver t z = _ from h2, NNReal.coe_mul, NNReal.coe_pow, mul_div_cancel₀ _ (ne hs)]
  rfl

theorem cut_dl (γ : ℝ) (hs : 0 < s) (hx : ∃ a, Drives a x.2) (t : ℝ≥0) : cutAt γ (dl γ s x) (s ^ 2 * t) = dl γ s (cutAt γ x t) := by
  have ha := capOf_spec hx
  have hb := capOf_spec (drives_dl hs ha)
  obtain ⟨h1, h2⟩ := scaled hs ha hb
  refine Prod.ext ?_ (h2 t)
  have hi : 0 < (s : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hs)
  show chg γ hWin ((capOf (x.2.map (dilation s))).unzip (s ^ 2 * t)) (chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) x.1) =
    chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) (chg γ hWin ((capOf x.2).unzip t) x.1)
  rw [chg_comp γ (conf_mul_half hi) (S29N0.unzip_conf hb _), chg_comp γ (S29N0.unzip_conf ha _) (conf_mul_half hi)]
  refine S29N0.chg_congr γ (fun z hz => ?_) x.1
  have h3 := unzip_dl hs hb h1 t ((conf_mul_half hi).maps hz)
  have e : ((s : ℝ) : ℂ) * mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ) z = z := by
    show ((s : ℝ) : ℂ) * ((((s : ℝ)⁻¹ : ℝ) : ℂ) * z) = z
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (ne hs)]
  rw [e] at h3
  show (((s : ℝ)⁻¹ : ℝ) : ℂ) * (capOf (x.2.map (dilation s))).unzip (s ^ 2 * t) z = _
  rw [h3, Complex.ofReal_inv, inv_mul_cancel_left₀ (ne hs)]
  rfl

end MoT.S35J3
