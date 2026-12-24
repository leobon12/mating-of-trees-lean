import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S35S1A
import MoT.Pf.S27_F1

/-!
# 35.S1, part B: times, sizes and marks of the jumps are a Poisson process

As 27.F1(a) (`Pf.S27_F1.f1_marked_poisson`), for marks in any measurable space; only the point measure of the marked jumps is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Pf.S27_F1
open MoT.Sec27 (levyUp)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

omit [IsMarkovKernel K] in
/-- The conditional law of the marks of finitely many jumps, listed by the measurable enumeration of `Psi`. -/
theorem marks_key (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r)))
    (F : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set 𝓓) (hA : ∀ i, MeasurableSet (A i)) {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B)
    (hBE : ∀ ω, path X ω ∈ B → ∀ q ∈ F, q ∈ idx (path X ω)) :
    P (path X ⁻¹' B ∩ {ω | ∀ q ∈ F, D (tm (lev q.1) q.2 (path X ω)) ω ∈ A q})
      = ∫⁻ ω in path X ⁻¹' B, ∏ q ∈ F, K (sz (lev q.1) q.2 (path X ω)) (A q) ∂P := by
  have hgood : ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ ∀ j, total (lev j) (path X ω) = ⊤ := by
    filter_upwards [hX.cadlag, ae_all_iff.2 fun j => (ae_total hp hX (lev_pos j))] with ω h1 h2
    exact ⟨h1, fun j => (h2 j).2⟩
  set e : F ≃ Fin F.card := F.equivFin with he
  set v : Fin F.card → (ℝ≥0 → ℝ) → ℝ≥0 := fun k z =>
    if z ∈ B then tm (lev (e.symm k).1.1) (e.symm k).1.2 z else tm (lev 0) k z with hv
  have hvm : ∀ k, Measurable (v k) := fun k => Measurable.ite hB (measurable_tm _ _) (measurable_tm _ _)
  set V : Fin F.card → Ω → ℝ≥0 := fun k ω => v k (path X ω) with hV
  have hVm : ∀ k, Measurable[MeasurableSpace.comap (path X) MeasurableSpace.pi] (V k) := fun k =>
    (hvm k).comp (comap_measurable (path X))
  have hnth : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ r, ((lev 0 : ℝ) < jump (path X ω) r) ∧ (big (lev 0) r (path X ω)).encard = (k + 1 : ℕ) ∧
      tm (lev 0) k (path X ω) = r := by
    filter_upwards [hgood] with ω h k
    obtain ⟨r, -, h2, h3, h4⟩ := exists_nth h.1 (lev_pos 0) (show ((k + 1 : ℕ) : ℕ∞) ≤ total (lev 0) (path X ω) by
      rw [h.2 0]; exact le_top)
    exact ⟨r, h2, h3, h4⟩
  have hmem : ∀ ω, path X ω ∈ B → ∀ k : Fin F.card, (e.symm k).1 ∈ idx (path X ω) := fun ω h k => hBE ω h _ (e.symm k).2
  have hVJ : ∀ᵐ ω ∂P, ∀ k, V k ω ∈ jumps (path X ω) := by
    filter_upwards [hgood, hnth] with ω h hn k
    simp only [hV, hv]
    split_ifs with hb
    · exact (idx_jump h.1 (hmem ω hb k)).1
    · obtain ⟨r, h1, -, h3⟩ := hn k
      rw [h3]
      exact (lev_pos 0).trans h1
  have hVinj : ∀ᵐ ω ∂P, Function.Injective fun k => V k ω := by
    filter_upwards [hgood, hnth] with ω h hn k k' hkk
    simp only [hV, hv] at hkk
    split_ifs at hkk with hb
    · exact e.symm.injective (Subtype.ext (idx_inj h.1 (hmem ω hb k) (hmem ω hb k') hkk))
    · obtain ⟨r, -, h2, h3⟩ := hn k
      obtain ⟨r', -, h2', h3'⟩ := hn k'
      have hrr : r = r' := by rw [← h3, ← h3']; exact hkk
      subst hrr
      rw [h2] at h2'
      exact Fin.ext (Nat.succ_injective (by exact_mod_cast h2' : (k : ℕ) + 1 = (k' : ℕ) + 1))
  have hmain := hD F.card V hVm hVJ hVinj (path X ⁻¹' B) ⟨B, hB, rfl⟩ (fun k => A (e.symm k).1) (fun k => hA _)
  have hVY : ∀ ω, path X ω ∈ B → ∀ k, V k ω = tm (lev (e.symm k).1.1) (e.symm k).1.2 (path X ω) := by
    intro ω hb k
    simp only [hV, hv]
    rw [ite_eq_left hb]
  have hL : path X ⁻¹' B ∩ {ω | ∀ q ∈ F, D (tm (lev q.1) q.2 (path X ω)) ω ∈ A q}
      = path X ⁻¹' B ∩ {ω | ∀ k, D (V k ω) ω ∈ A (e.symm k).1} := by
    ext ω
    refine and_congr_right fun hb => ⟨fun ha k => ?_, fun ha q hq => ?_⟩
    · rw [hVY ω hb k]
      exact ha _ (e.symm k).2
    · have := ha (e ⟨q, hq⟩)
      rw [hVY ω hb, e.symm_apply_apply] at this
      exact this
  have hBn : NullMeasurableSet (path X ⁻¹' B) P := (aemeasurable_path hX.meas hX.cadlag).nullMeasurableSet_preimage hB
  rw [hL, hmain]
  refine lintegral_congr_ae ((ae_restrict_iff'₀ hBn).2 ?_)
  filter_upwards [hgood] with ω h hb
  rw [← Finset.prod_coe_sort F]
  refine (Fintype.prod_equiv e _ _ fun q => ?_).symm
  rw [hVY ω hb, e.symm_apply_apply, ← (idx_jump h.1 (hBE ω hb _ q.2)).2]

/-- The indices of `Psi` are the jumps. -/
theorem idx_bij {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    Function.Bijective fun q : idx x => (⟨tm (lev q.1.1) q.1.2 x, (idx_jump hx q.2).1⟩ : jumps x) := by
  refine ⟨fun q q' h => Subtype.ext (idx_inj hx q.2 q'.2 (congrArg Subtype.val h)), fun ⟨r, hr⟩ => ?_⟩
  have h1 : Psi x ({r} ×ˢ univ) = 1 := by
    rw [Psi_eq hx, MoT.POIA.markMeasure_singleton hr MeasurableSet.univ]
    simp
  rw [Psi_apply x ((measurableSet_singleton r).prod MeasurableSet.univ)] at h1
  obtain ⟨q, hq⟩ : ∃ q : ℕ × ℕ, {x | q ∈ idx x}.indicator
      (fun x => (({r} : Set ℝ≥0) ×ˢ (univ : Set ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev q.1) q.2 x, sz (lev q.1) q.2 x)) x ≠ 0 := by
    by_contra! h
    rw [tsum_congr h, tsum_zero] at h1
    exact zero_ne_one h1
  have hq1 : q ∈ idx x := mem_of_indicator_ne_zero (s := {x | q ∈ idx x}) hq
  rw [indicator_of_mem (show x ∈ {x | q ∈ idx x} from hq1)] at hq
  exact ⟨⟨q, hq1⟩, Subtype.ext (mem_of_indicator_ne_zero hq).1⟩

/-- Moving the size from the point to the mark. -/
theorem map_assoc_intensity' {μ : Measure ℝ≥0} {ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] :
    ((μ.prod ν) ⊗ₘ (K.comap (Prod.snd : ℝ≥0 × ℝ → ℝ) measurable_snd)).map MeasurableEquiv.prodAssoc = μ.prod (ν ⊗ₘ K) := by
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet (MeasurableEquiv.prodAssoc ⁻¹' A : Set ((ℝ≥0 × ℝ) × 𝓓)) := MeasurableEquiv.prodAssoc.measurable hA
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hA, Measure.compProd_apply hA',
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA').aemeasurable, Measure.prod_apply hA]
  refine lintegral_congr fun t => ?_
  rw [Measure.compProd_apply (measurable_prodMk_left hA)]
  rfl

/-- The marked jumps, for a process with measurable coordinates. -/
theorem marked_poisson_of_measurable (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r)))
    (hN : AEMeasurable (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω)) P) :
    IsPoisson (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω))
      (leb.prod (levyUp p ⊗ₘ K)) P := by
  obtain ⟨N, hNm, hNP, hae⟩ := stable_jumps hX hp one_pos
  have hXp : Measurable (path X) := measurable_pi_iff.2 hXm
  obtain ⟨d₀⟩ : Nonempty 𝓓 := nonempty_of_isProbabilityMeasure (K 0)
  set E : ℕ × ℕ → Set Ω := fun q => {ω | q ∈ idx (path X ω)} with hE
  set x : ℕ × ℕ → Ω → ℝ≥0 × ℝ := fun q ω => (tm (lev q.1) q.2 (path X ω), sz (lev q.1) q.2 (path X ω)) with hx
  set y : ℕ × ℕ → Ω → 𝓓 := fun q ω => if ω ∈ E q then D (tm (lev q.1) q.2 (path X ω)) ω else d₀ with hy
  have hEm : ∀ q, MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] (E q) := fun q => ⟨_, measurableSet_idx q, rfl⟩
  have hxm : ∀ q, Measurable[MeasurableSpace.comap (path X) MeasurableSpace.pi] (x q) := fun q =>
    ((measurable_tm _ _).prodMk (measurable_sz _ _)).comp (comap_measurable (path X))
  set K' : Kernel (ℝ≥0 × ℝ) 𝓓 := K.comap Prod.snd measurable_snd with hK'
  have hkey : ∀ (F : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set 𝓓), (∀ i, MeasurableSet (A i)) → ∀ G,
      MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] G →
      (∀ i ∈ F, G ⊆ E i) → P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K' (x i ω) (A i) ∂P := by
    intro F A hA G hG hGE
    obtain ⟨B, hB, rfl⟩ := hG
    have := marks_key hp hX hD F A hA hB (fun ω hω q hq => hGE q hq hω)
    refine Eq.trans (congrArg P ?_) this
    ext ω
    refine and_congr_right fun hb => forall₂_congr fun q hq => ?_
    rw [hy]
    simp only [ite_eq_left (hGE q hq hb)]
  -- the marks are measurable up to null sets
  have hyn : ∀ q (A : Set 𝓓), MeasurableSet A → NullMeasurableSet (y q ⁻¹' A) P := by
    intro q A hA
    have hEq : MeasurableSet (E q) := hXp.comap_le _ (hEm q)
    have h1 := hkey {q} (fun _ => A) (fun _ => hA) (E q) (hEm q) (fun i hi => by rw [Finset.mem_singleton.1 hi])
    have h2 := hkey {q} (fun _ => Aᶜ) (fun _ => hA.compl) (E q) (hEm q) (fun i hi => by rw [Finset.mem_singleton.1 hi])
    simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h1 h2
    have hs : P (E q ∩ y q ⁻¹' A) + P (E q ∩ (y q ⁻¹' A)ᶜ) = P (E q) := by
      refine (congrArg₂ (· + ·) h1 h2).trans ?_
      have hm : Measurable fun ω => K' (x q ω) A := (K'.measurable_coe hA).comp ((hxm q).mono hXp.comap_le le_rfl)
      rw [← lintegral_add_left hm]
      simp only [prob_add_prob_compl hA, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have h3 := nullMeasurable_of_split hEq hs
    have h4 : MeasurableSet ((E q)ᶜ ∩ {_ω | d₀ ∈ A}) := hEq.compl.inter (MeasurableSet.const _)
    refine (h3.union h4.nullMeasurableSet).congr (Eventually.of_forall fun ω => propext ?_)
    show (ω ∈ E q ∧ y q ω ∈ A) ∨ (ω ∉ E q ∧ d₀ ∈ A) ↔ y q ω ∈ A
    by_cases hω : ω ∈ E q
    · simp [hω]
    · simp [hy, hω]
  have hsum : ∀ᵐ ω ∂P, markMeasure (jumps (path X ω)) (fun r => (jump (path X ω) r, D r ω))
      = (Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω).map MeasurableEquiv.prodAssoc := by
    filter_upwards [hae] with ω h
    have hcad := h.1
    have hbij := idx_bij h.1
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hA, Measure.sum_apply _ (MeasurableEquiv.prodAssoc.measurable hA),
      markMeasure, Measure.sum_apply _ hA, ← (Equiv.ofBijective _ hbij).tsum_eq]
    have h2 : ∀ q, (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω (MeasurableEquiv.prodAssoc ⁻¹' A)
        = (idx (path X ω)).indicator (fun q => Measure.dirac (x q ω, y q ω) (MeasurableEquiv.prodAssoc ⁻¹' A)) q := by
      intro q
      by_cases hq : q ∈ idx (path X ω)
      · rw [indicator_of_mem hq, indicator_of_mem (show ω ∈ E q from hq)]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show ω ∉ E q from hq)]
        rfl
    rw [tsum_congr h2, ← tsum_subtype (idx (path X ω)) fun q => Measure.dirac (x q ω, y q ω) (MeasurableEquiv.prodAssoc ⁻¹' A)]
    refine tsum_congr fun q => ?_
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (MeasurableEquiv.prodAssoc.measurable hA)]
    have h3 : y q ω = D (tm (lev q.1.1) q.1.2 (path X ω)) ω := by
      rw [hy]
      exact ite_eq_left q.2
    have h4 : (MeasurableEquiv.prodAssoc (x q ω, y q ω) : ℝ≥0 × ℝ × 𝓓)
        = (tm (lev q.1.1) q.1.2 (path X ω), jump (path X ω) (tm (lev q.1.1) q.1.2 (path X ω)), D (tm (lev q.1.1) q.1.2 (path X ω)) ω) := by
      rw [h3, ← (idx_jump h.1 q.2).2]
      rfl
    show A.indicator 1 _ = A.indicator 1 (MeasurableEquiv.prodAssoc (x q ω, y q ω))
    rw [h4]
    rfl
  have hN2 : AEMeasurable (fun ω => Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω) P := by
    refine ((Measure.measurable_map _ MeasurableEquiv.prodAssoc.symm.measurable).comp_aemeasurable (hN.congr hsum)).congr
      (Eventually.of_forall fun ω => ?_)
    show Measure.map _ (Measure.map _ _) = _
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hbase : N =ᵐ[P] fun ω => Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω)) ω := by
    filter_upwards [hae] with ω h
    rw [h.2.2.2, ← Psi_eq h.1]
    rfl
  have hmark := marked_null (K := K') hXp.comap_le hEm hxm hyn (hNm.aemeasurable.congr hbase) hN2
    (MoT.POIA.of_identDistrib hNP (IdentDistrib.of_ae_eq hNm.aemeasurable hbase)) hkey
  have hmap := MoT.POIA.isPoisson_map hmark (MeasurableEquiv.prodAssoc (α := ℝ≥0) (β := ℝ) (γ := 𝓓)).measurable
  rw [IntSt, map_assoc_intensity', ← levyUp_eq] at hmap
  exact MoT.POIA.of_identDistrib hmap (IdentDistrib.of_ae_eq hN hsum).symm

end MoT.S35S1
