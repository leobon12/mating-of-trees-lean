import MoT.LevBasic

/-!
# 32.L6c, part G: a measurable version of the process; the past is independent of the increments
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finitely many times on a grid through `0` and `t`. -/
theorem exists_grid (F : Finset ℝ≥0) (h0 : 0 ∈ F) : ∃ τ : ℕ → ℝ≥0, Monotone τ ∧ τ 0 = 0 ∧ ∀ s ∈ F, ∃ k, τ k = s := by
  have hc : 0 < F.card := Finset.card_pos.2 ⟨0, h0⟩
  let τ : ℕ → ℝ≥0 := fun k => F.orderEmbOfFin rfl ⟨min k (F.card - 1), by omega⟩
  have hm : Monotone τ := fun a b hab => (F.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (min_le_min_right _ hab))
  have hs : ∀ s ∈ F, ∃ k, τ k = s := by
    intro s hs
    have : s ∈ range (F.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hs
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    rw [← hi]
    exact congrArg _ (Fin.ext (min_eq_left (by have := i.2; omega)))
  obtain ⟨k, hk⟩ := hs 0 h0
  exact ⟨τ, hm, le_antisymm (hk ▸ hm (Nat.zero_le k)) zero_le, hs⟩

theorem indep_past {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hi : HasIndepIncrements X P) (t : ℝ≥0) :
    Indep (⨆ s : Iic t, MeasurableSpace.comap (X s) inferInstance)
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (t + u) ω - X t ω) MeasurableSpace.pi) P := by
  have e : (⨆ s : Iic t, MeasurableSpace.comap (X s) inferInstance) =
      MeasurableSpace.comap (fun ω (s : Iic t) => X s ω) MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun s => by rw [MeasurableSpace.comap_comp]; rfl
  rw [e]
  refine IndepFun.process_indepFun_process (X := fun (s : Iic t) ω => X s ω) (Y := fun (u : ℝ≥0) ω => X (t + u) ω - X t ω)
    (fun s => hm s) (fun u => (hm _).sub (hm _)) fun I J => ?_
  obtain ⟨τ, h1, h2, h3⟩ := exists_grid (insert 0 (insert t (I.image Subtype.val ∪ J.image (t + ·)))) (Finset.mem_insert_self _ _)
  obtain ⟨N, hN⟩ := h3 t (by simp)
  have hI : ∀ s : I, ∃ k ≤ N, τ k = s.1.1 := fun s => by
    obtain ⟨k, hk⟩ := h3 s.1.1 (by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2))))
    rcases le_total k N with h | h
    · exact ⟨k, h, hk⟩
    · exact ⟨N, le_rfl, le_antisymm (hk ▸ h1 h) (hN ▸ s.1.2)⟩
  have hJ : ∀ u : J, ∃ k, N ≤ k ∧ τ k = t + u.1 := fun u => by
    obtain ⟨k, hk⟩ := h3 (t + u.1) (by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ u.2))))
    rcases le_total N k with h | h
    · exact ⟨k, h, hk⟩
    · exact ⟨N, le_rfl, le_antisymm (hN.trans_le le_self_add) (hk ▸ h1 h)⟩
  choose a ha ha' using hI
  choose b hb hb' using hJ
  let Δ : ℕ → Ω → ℝ := fun i ω => X (τ (i + 1)) ω - X (τ i) ω
  let R := J.attach.sup b
  have hbR : ∀ u : J, b u ≤ R := fun u => Finset.le_sup (f := b) (Finset.mem_attach _ u)
  have hind := (hi.nat h1).indepFun_finset (Finset.range N) (Finset.Ico N R)
    (Finset.disjoint_left.2 fun i h h' => by
      have := Finset.mem_range.1 h
      have := (Finset.mem_Ico.1 h').1
      omega) fun i => (hm _).sub (hm _)
  let φ : (Finset.range N → ℝ) → I → ℝ := fun g s => ∑ i, if i.1 < a s then g i else 0
  let ψ : (Finset.Ico N R → ℝ) → J → ℝ := fun g u => ∑ i, if i.1 < b u then g i else 0
  have hφ : Measurable φ := measurable_pi_iff.2 fun s => Finset.measurable_fun_sum _ fun i _ => by
    split_ifs <;> fun_prop
  have hψ : Measurable ψ := measurable_pi_iff.2 fun s => Finset.measurable_fun_sum _ fun i _ => by
    split_ifs <;> fun_prop
  refine (hind.comp hφ hψ).congr ?_ (.of_forall fun ω => ?_)
  · filter_upwards [h0] with ω hω
    funext s
    have h4 : ∑ i : Finset.range N, (if i.1 < a s then Δ i ω else 0) = ∑ i ∈ Finset.range (a s), Δ i ω := by
      rw [Finset.sum_coe_sort (Finset.range N) fun i => if i < a s then Δ i ω else 0, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_range]
      have := ha s
      omega
    show ∑ i : Finset.range N, (if i.1 < a s then Δ i ω else 0) = X s.1.1 ω
    rw [h4, Finset.sum_range_sub (fun i => X (τ i) ω), h2, hω, sub_zero, ha']
  · funext u
    have h4 : ∑ i : Finset.Ico N R, (if i.1 < b u then Δ i ω else 0) = ∑ i ∈ Finset.Ico N (b u), Δ i ω := by
      rw [Finset.sum_coe_sort (Finset.Ico N R) fun i => if i < b u then Δ i ω else 0, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have := hbR u
      omega
    show ∑ i : Finset.Ico N R, (if i.1 < b u then Δ i ω else 0) = X (t + u.1) ω - X t ω
    rw [h4, Finset.sum_Ico_sub (f := fun i => X (τ i) ω) (hb u), hb', hN]

/-- A measurable version with the same paths, almost surely. -/
theorem exists_version {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ t, AEMeasurable (Y t) P) (hc : ∀ᵐ ω ∂P, IsCadlag (path Y ω)) :
    ∃ Y' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y' t)) ∧ ∀ᵐ ω ∂P, path Y' ω = path Y ω := by
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd : ∀ t : ℝ≥0, ∃ s : ℕ → ℕ, Tendsto (fun k => d (s k)) atTop (𝓝[>] t) := fun t => by
    have h : ∀ k : ℕ, ∃ n, d n ∈ Ioo t (t + 1 / ((k : ℝ≥0) + 1)) := fun k => by
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (lt_add_of_pos_right t (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1))))
      exact ⟨n, hn⟩
    choose s hs using h
    refine ⟨s, tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => (hs k).1⟩⟩
    have h0 : Tendsto (fun k : ℕ => t + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => (hs k).1.le) fun k => (hs k).2.le
  choose s hs using hd
  refine ⟨fun t ω => limsup (fun k => (hm (d (s t k))).mk _ ω) atTop, fun t => Measurable.limsup fun k => (hm _).measurable_mk, ?_⟩
  filter_upwards [hc, ae_all_iff.2 fun n => (hm (d n)).ae_eq_mk] with ω h1 h2
  funext t
  show limsup (fun k => (hm (d (s t k))).mk _ ω) atTop = Y t ω
  simp only [← h2]
  exact (((h1.1 t).tendsto).comp (hs t)).limsup_eq

/-- The stable process depends on the paths up to null sets only. -/
theorem posStable_congr {p a : ℝ} {X X' : ℝ≥0 → Ω → ℝ} (hX : IsPosStable p a X P) (he : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    IsPosStable p a X' P := by
  have h1 : ∀ t, X t =ᵐ[P] X' t := fun t => by filter_upwards [he] with ω hω using hω t
  have hm : ∀ t, AEMeasurable (X' t) P := fun t => (hX.meas t).congr (h1 t)
  refine { meas := hm, zero := ?_, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := ?_, laplace := fun t l hl => ?_ }
  · filter_upwards [hX.zero, h1 0] with ω a b using b ▸ a
  · exact (hX.indep n t ht).congr fun i => (h1 _).sub (h1 _)
  · exact ⟨(hm t).sub (hm s), hm _, (Measure.map_congr ((h1 t).sub (h1 s)).symm).trans
      ((hX.stat s t hst).map_eq.trans (Measure.map_congr (h1 _)))⟩
  · filter_upwards [hX.cadlag, he] with ω a b
    have : path X' ω = path X ω := funext fun t => (b t).symm
    rw [this]; exact a
  · rw [← hX.laplace t l hl]
    refine integral_congr_ae ?_
    filter_upwards [h1 t] with ω hω
    rw [hω]

end MoT.S32L6C
