import MoT.S27O3A
import MoT.S27O3C

/-!
# 27.O3, part G: the surface code as a Borel function of the records of the segments

`Code N ρ`: line coordinates; sizes and marks; the matrix of the heights modulo the sizes, for the enumeration by bands and sizes.
`pnt_eq`: the point which the function finds, for records given by families of points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3

variable {𝓓 : Type} [MeasurableSpace 𝓓]

/-- Number of the segment in its band, time, size, mark. -/
abbrev Pt (𝓓 : Type) : Type := ℕ × ℝ≥0 × ℝ × 𝓓

def szP (s : Pt 𝓓) : ℝ := s.2.2.1
theorem measurable_szP : Measurable (szP : Pt 𝓓 → ℝ) := measurable_fst.comp (measurable_snd.comp measurable_snd)

/-- The points of the band `m`: the `N` segments of length `1/N` in `[m,m+1]`. -/
def bandM (N m : ℕ) (ρ : ℕ → Rcd 𝓓) : Measure (Pt 𝓓) := ∑ c ∈ Finset.range N, (ρ (m * N + c)).2.map fun s => (c, s)

theorem measurable_bandM (N m : ℕ) : Measurable (bandM N m : (ℕ → Rcd 𝓓) → _) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [bandM, Measure.finsetSum_apply]
  refine Finset.measurable_fun_sum _ fun c _ => ?_
  have h1 : Measurable fun s : ℝ≥0 × ℝ × 𝓓 => (c, s) := measurable_prodMk_left
  simp only [Measure.map_apply h1 hA]
  exact (Measure.measurable_coe (h1 hA)).comp (measurable_snd.comp (measurable_pi_apply _))

theorem bandM_eq (N m : ℕ) {ρ : ℕ → Rcd 𝓓} {J : ℕ → Type} (t : ∀ j, J j → ℝ≥0) (c : ∀ j, J j → ℝ × 𝓓) (h : ∀ j, (ρ j).2 = pts (t j) (c j)) :
    bandM N m ρ = Measure.sum fun i : (Σ k : Fin N, J (m * N + k)) => Measure.dirac ((i.1 : ℕ), t _ i.2, c _ i.2) := by
  refine Measure.ext fun A hA => ?_
  rw [bandM, Measure.finsetSum_apply, Measure.sum_apply _ hA, ENNReal.tsum_sigma', tsum_fintype, ← Fin.sum_univ_eq_sum_range
    (fun k => ((ρ (m * N + k)).2.map fun s => (k, s)) A) N]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, map_pts measurable_prodMk_left, Measure.sum_apply _ hA]

variable [StandardBorelSpace 𝓓] [Nonempty 𝓓]

def pk (k : ℕ) : Measure (Pt 𝓓) → Pt 𝓓 := (exists_pick (S := Pt 𝓓) measurable_szP k).choose
theorem measurable_pk (k : ℕ) : Measurable (pk k : Measure (Pt 𝓓) → Pt 𝓓) := (exists_pick (S := Pt 𝓓) measurable_szP k).choose_spec.1

/-- The point `(m,k)`, and the number of its segment. -/
def pnt (N : ℕ) (ρ : ℕ → Rcd 𝓓) (i : ℕ × ℕ) : Pt 𝓓 := pk i.2 (bandM N i.1 ρ)
def seg (N : ℕ) (ρ : ℕ → Rcd 𝓓) (i : ℕ × ℕ) : ℕ := i.1 * N + (pnt N ρ i).1

theorem measurable_pnt (N : ℕ) (i : ℕ × ℕ) : Measurable fun ρ : ℕ → Rcd 𝓓 => pnt N ρ i := (measurable_pk _).comp (measurable_bandM _ _)
theorem measurable_seg (N : ℕ) (i : ℕ × ℕ) : Measurable fun ρ : ℕ → Rcd 𝓓 => seg N ρ i :=
  (measurable_const_add (i.1 * N)).comp (measurable_fst.comp (measurable_pnt N i))

/-- The record of the segment of the point `i`. -/
theorem measurable_rec (N : ℕ) (i : ℕ × ℕ) : Measurable fun ρ : ℕ → Rcd 𝓓 => ρ (seg N ρ i) := by
  have h : Measurable fun x : (ℕ → Rcd 𝓓) × ℕ => x.1 x.2 := measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact h.comp (measurable_id.prodMk (measurable_seg N i))

/-- Line coordinates; sizes and marks; matrix. -/
abbrev Cod (𝓓 : Type) : Type := (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ × 𝓓) × (ℕ × ℕ → ℕ × ℕ → ℝ)

def Code (p : ℝ) (N : ℕ) (ρ : ℕ → Rcd 𝓓) : Cod 𝓓 :=
  (fun i => (seg N ρ i : ℝ) / N + LC (pth p (ρ (seg N ρ i))) (pnt N ρ i).2.1, fun i => (pnt N ρ i).2.2,
    fun i i' => if seg N ρ i = seg N ρ i' then
      modLen (pnt N ρ i).2.2.1 (HT (pth p (ρ (seg N ρ i))) (pnt N ρ i).2.1 (pnt N ρ i').2.1) else 0)

theorem measurable_modLen : Measurable fun x : ℝ × ℝ => modLen x.1 x.2 :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_snd measurable_const

theorem measurable_Code (p : ℝ) (N : ℕ) : Measurable (Code p N : (ℕ → Rcd 𝓓) → Cod 𝓓) := by
  have ht : ∀ i, Measurable fun ρ : ℕ → Rcd 𝓓 => (pnt N ρ i).2.1 := fun i => measurable_fst.comp (measurable_snd.comp (measurable_pnt N i))
  have hl : ∀ i, Measurable fun ρ : ℕ → Rcd 𝓓 => (pnt N ρ i).2.2 := fun i => measurable_snd.comp (measurable_snd.comp (measurable_pnt N i))
  refine (measurable_pi_iff.2 fun i => ?_).prodMk ((measurable_pi_iff.2 fun i => hl i).prodMk
    (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' => ?_))
  · have h1 : Measurable fun ρ : ℕ → Rcd 𝓓 => ((seg N ρ i : ℕ) : ℝ) / N :=
      (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (measurable_seg N i)).div_const _)
    exact h1.add (meas_LC (measurable_rec N i) (ht i))
  · refine Measurable.ite (measurableSet_eq_fun (measurable_seg N i) (measurable_seg N i')) ?_ measurable_const
    have h2 : Measurable fun ρ : ℕ → Rcd 𝓓 => ((pnt N ρ i).2.2.1, HT (pth p (ρ (seg N ρ i))) (pnt N ρ i).2.1 (pnt N ρ i').2.1) :=
      (measurable_fst.comp (hl i)).prodMk (meas_HT (measurable_rec N i) (ht i) (ht i'))
    exact measurable_modLen.comp h2

/-- **Which point is found.** -/
theorem pnt_eq {N : ℕ} {ρ : ℕ → Rcd 𝓓} {J : ℕ → Type} {t : ∀ j, J j → ℝ≥0} {c : ∀ j, J j → ℝ × 𝓓} (h : ∀ j, (ρ j).2 = pts (t j) (c j))
    {m k : ℕ} (h0 : ∀ i : (Σ l : Fin N, J (m * N + l)), 0 < (c _ i.2).1)
    (hf : ∀ δ : ℝ, 0 < δ → {i : (Σ l : Fin N, J (m * N + l)) | δ < (c _ i.2).1}.Finite) (i₀ : Σ l : Fin N, J (m * N + l))
    (hd : ∀ i : (Σ l : Fin N, J (m * N + l)), (c _ i.2).1 = (c _ i₀.2).1 → i = i₀)
    (hk : {i : (Σ l : Fin N, J (m * N + l)) | (c _ i₀.2).1 < (c _ i.2).1}.ncard = k) :
    pnt N ρ (m, k) = ((i₀.1 : ℕ), t _ i₀.2, c _ i₀.2) := by
  rw [pnt, bandM_eq N m t c h]
  exact (exists_pick (S := Pt 𝓓) measurable_szP k).choose_spec.2 _ _ h0 hf i₀ hd hk

end MoT.S27O3
