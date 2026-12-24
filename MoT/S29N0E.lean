import MoT.S29N0B

/-!
# Piece 29.N0, part E: two cuts one after the other
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

/-- The trace is read off the driver. -/
theorem eta_tip (h : Zip.Drives a c) (t : ℝ≥0) : a.η t = loewnerTip (drv a) t := by
  rw [← gBar_zero h t]; rfl

theorem tail_tail (a : Stage) (t u : ℝ≥0) : tail (tail a t) u = tail a (t + u) := by
  have hW : (tail (tail a t) u).W = (tail a (t + u)).W := by
    funext r
    change a.W (t + (u + r)) - a.W t - (a.W (t + u) - a.W t) = a.W (t + u + r) - a.W (t + u)
    rw [add_assoc]; ring
  have hη : (tail (tail a t) u).η = (tail a (t + u)).η := by
    funext r
    have h1 : QuantumZipper.fwdMapInv (QuantumZipper.RS.shiftDrive (drv (tail a t)) u) r =
        QuantumZipper.fwdMapInv (QuantumZipper.RS.shiftDrive (drv a) (t + u : ℝ≥0)) r := by
      rw [← unzip_tail, ← unzip_tail]
      unfold Stage.unzip Drive.realDriver
      rw [hW]
    change extendFrom _ (QuantumZipper.fwdMapInv _ r) 0 = extendFrom _ (QuantumZipper.fwdMapInv _ r) 0
    exact congrArg (fun F => extendFrom QuantumZipper.H F 0) h1
  unfold tail at hW hη ⊢
  simp only at hW hη
  simp only [Stage.mk.injEq, Drive.mk.injEq, and_true]
  exact ⟨hW, hη⟩

theorem future_future (h : Zip.Drives a c) (t u : ℝ≥0) : (tail a t).liftedFuture u = a.liftedFuture (t + u) := by
  rw [← (drives_tail (drives_tail h t) u).path, ← (drives_tail h (t + u)).path, tail_tail]

theorem unzip_congr {b : Stage} (hW : a.W = b.W) (t : ℝ≥0) : a.unzip t = b.unzip t := by
  unfold Stage.unzip Drive.realDriver; rw [hW]

theorem chg_congr (γ : ℝ) {f g : ℂ → ℂ} (hfg : EqOn f g IGBlueprint.H) (h : HField) : chg γ hWin f h = chg γ hWin g h := by
  refine Lib.N21_2Fin.pullAdd_congr_window h hfg fun z hz => ?_
  unfold corr
  rw [hfg.deriv hWin.isOpen hz]

theorem cut_cut_all (γ : ℝ) {x : HField × Curve} (hx : x.2 ∈ Chords) (t u : ℝ≥0) :
    (Zip.cutAt γ x t).2 ∈ Chords ∧
    ((Zip.capOf (Zip.cutAt γ x t).2).η = (tail (Zip.capOf x.2) t).η ∧ (Zip.capOf (Zip.cutAt γ x t).2).W = (tail (Zip.capOf x.2) t).W) ∧
    Zip.cutAt γ (Zip.cutAt γ x t) u = Zip.cutAt γ x (t + u) := by
  have hd := Zip.capOf_spec hx
  have hd' := drives_tail hd t
  have hx' : (Zip.cutAt γ x t).2 ∈ Chords := ⟨_, hd'⟩
  obtain ⟨h1, h2, h3⟩ := (Zip.capOf_spec hx').unique hd' u
  refine ⟨hx', ⟨h1, h2⟩, Prod.ext ?_ (h3.trans (future_future hd t u))⟩
  show chg γ hWin ((Zip.capOf (Zip.cutAt γ x t).2).unzip u) (chg γ hWin ((Zip.capOf x.2).unzip t) x.1) =
    chg γ hWin ((Zip.capOf x.2).unzip (t + u)) x.1
  rw [unzip_congr h2, chg_comp γ (unzip_conf hd t) (unzip_conf hd' u)]
  exact chg_congr γ (fun z hz => (unzip_add hd t u hz).symm) x.1

end MoT.S29N0
