import MoT.S33M2U
import MoT.S33M2V
import MoT.S33M2H
import MoT.S33M2O

/-!
# 33.M2, part Y: the law of the record without marks
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Zip MoT.Sk33

/-- The indices of the jumps before `τ_a`. -/
def EE (a : ℝ) (q : ℕ × ℕ) : Set (ℝ≥0 → ℝ) := {x | q ∈ idx x ∧ tm (lev q.1) q.2 x < LT x a}

theorem measurableSet_EE (a : ℝ) (q : ℕ × ℕ) : MeasurableSet (EE a q) := by
  have h1 : Measurable fun x => LT x a := measurable_LT.comp (measurable_id.prodMk measurable_const)
  have h2 : MeasurableSet {x : ℝ≥0 → ℝ | tm (lev q.1) q.2 x < LT x a} := measurableSet_lt (measurable_tm _ _) h1
  exact (measurableSet_idx q).inter h2

/-- The jump with index `q`: time and size. -/
def xx (q : ℕ × ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 × ℝ := (tm (lev q.1) q.2 x, sz (lev q.1) q.2 x)

/-- The start time of the jump with index `q` in the rearrangement, as a Borel function. -/
def RR (ε a : ℝ) (N : ℕ) (q : ℕ × ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 := limUnder atTop fun n => ph ε a N n x (tm (lev q.1) q.2 x)

theorem measurable_RR (ε a : ℝ) (N : ℕ) (q : ℕ × ℕ) : Measurable (RR ε a N q) :=
  (StronglyMeasurable.limUnder fun n => (measurable_ph ε a N n (measurable_tm _ _)).stronglyMeasurable).measurable

/-- The jump with index `q` after the rearrangement. -/
def xr (ε a : ℝ) (N : ℕ) (q : ℕ × ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 × ℝ := (RR ε a N q x, sz (lev q.1) q.2 x)

theorem pts_eq {S : Type*} [MeasurableSpace S] {a : ℝ} {x : ℝ≥0 → ℝ} (hx : Reg x) {y : ℕ × ℕ → (ℝ≥0 → ℝ) → S} {g : ℝ≥0 → S}
    (h : ∀ q, q ∈ idx x → tm (lev q.1) q.2 x ∈ segJumps x 0 a → y q x = g (tm (lev q.1) q.2 x)) :
    pts (EE a) y x = Measure.sum fun r : segJumps x 0 a => Measure.dirac (g r) := by
  rw [sum_idx hx.cad (fun r hr => hr.1) fun r => Measure.dirac (g r), pts]
  congr 1
  funext q
  have hiff : x ∈ EE a q ↔ q ∈ idx x ∧ tm (lev q.1) q.2 x ∈ segJumps x 0 a := by
    refine and_congr_right fun hq => ?_
    rw [LT_eq hx.cad, segJumps_iff hx]
    exact ⟨fun h => ⟨(idx_jump hx.cad hq).1, h⟩, fun h => h.2⟩
  by_cases hq : x ∈ EE a q
  · rw [indicator_of_mem hq, ite_eq_left (hiff.1 hq), h q (hiff.1 hq).1 (hiff.1 hq).2]
  · rw [indicator_of_notMem hq, ite_eq_right fun h => hq (hiff.2 h)]

/-- The start time as limit. -/
theorem RR_eq {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {x : ℝ≥0 → ℝ} (G : Good ε a N x) {q : ℕ × ℕ}
    (hq : tm (lev q.1) q.2 x ∈ segJumps x 0 a) : RR ε a N q x = rearrStart x a ε N (tm (lev q.1) q.2 x) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [reach hε ha hN G] with n hn
  exact start_eq hε ha hN G hn hq

/-- The record without marks, as a Borel function of the path. -/
def Fw (a : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0 × Measure (ℝ≥0 × ℝ) := (LT x a, pts (EE a) xx x)

/-- The rearranged record without marks. -/
def Rw' (ε a : ℝ) (N : ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 × Measure (ℝ≥0 × ℝ) := (LT x a, pts (EE a) (xr ε a N) x)

theorem measurable_LTa (a : ℝ) : Measurable fun x : ℝ≥0 → ℝ => LT x a := measurable_LT.comp (measurable_id.prodMk measurable_const)

theorem measurable_xx (q : ℕ × ℕ) : Measurable (xx q) := (measurable_tm _ _).prodMk (measurable_sz _ _)

theorem measurable_xr (ε a : ℝ) (N : ℕ) (q : ℕ × ℕ) : Measurable (xr ε a N q) := (measurable_RR ε a N q).prodMk (measurable_sz _ _)

theorem measurable_Fw (a : ℝ) : Measurable (Fw a) := (measurable_LTa a).prodMk (measurable_pts (measurableSet_EE a) measurable_xx)

theorem measurable_Rw (ε a : ℝ) (N : ℕ) : Measurable (Rw' ε a N) :=
  (measurable_LTa a).prodMk (measurable_pts (measurableSet_EE a) (measurable_xr ε a N))

/-- After enough steps the record of the new path is the rearranged record. -/
theorem Fw_zs {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {x : ℝ≥0 → ℝ} (G : Good ε a N x) :
    ∀ᶠ n : ℕ in atTop, Fw a (zs ε a N n x) = Rw' ε a N x := by
  filter_upwards [reach hε ha hN G] with n hn
  have I := inv_all hε ha hN G n
  have hz := G.regz n
  refine Prod.ext ?_ ?_
  · show LT _ a = LT x a
    rw [LT_eq hz.cad, LT_eq G.reg.cad, S_eq hε ha hN G]
  · show pts (EE a) xx _ = pts (EE a) (xr ε a N) x
    rw [pts_eq hz (g := fun r => (r, jump (zs ε a N n x) r)) fun q hq _ => by rw [xx, (idx_jump hz.cad hq).2],
      pts_eq G.reg (g := fun r => (rearrStart x a ε N r, jump x r)) fun q hq hq' => by
        rw [xr, RR_eq hε ha hN G hq', (idx_jump G.reg.cad hq).2]]
    have hmem : ∀ r : ℝ≥0, r ∈ segJumps x 0 a ↔ ph ε a N n x r ∈ segJumps (zs ε a N n x) 0 a := fun r => by
      rw [segJumps_iff G.reg, segJumps_iff hz, S_eq hε ha hN G]
      have e : r ∈ jumps x ↔ ph ε a N n x r ∈ jumps (zs ε a N n x) := by
        show 0 < jump x r ↔ 0 < jump (zs ε a N n x) (ph ε a N n x r)
        rw [I.jmp]
      rw [← e]
      exact and_congr_right fun h => (ph_lt hε ha hN G h).symm
    let g : segJumps x 0 a → segJumps (zs ε a N n x) 0 a := fun r => ⟨ph ε a N n x r, (hmem r).1 r.2⟩
    have hg : Function.Bijective g := by
      refine ⟨fun r r' h => Subtype.ext (I.inj (congrArg Subtype.val h)), fun s => ?_⟩
      obtain ⟨r, hr⟩ := I.surj s
      exact ⟨⟨r, (hmem r).2 (by rw [hr]; exact s.2)⟩, Subtype.ext hr⟩
    ext A hA
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← (Equiv.ofBijective g hg).tsum_eq]
    refine tsum_congr fun r => ?_
    show Measure.dirac (ph ε a N n x r, jump (zs ε a N n x) (ph ε a N n x r)) A = _
    rw [I.jmp, start_eq hε ha hN G hn r.2]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- If variables with one law are eventually equal to `g`, then `g` has this law. -/
theorem law_lim {V : Type*} [MeasurableSpace V] {f : ℕ → Ω → V} {g : Ω → V} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    {μ : Measure V} (hμ : ∀ n, P.map (f n) = μ) (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω = g ω) : P.map g = μ := by
  ext B hB
  have hi : Measurable (B.indicator (1 : V → ℝ≥0∞)) := measurable_one.indicator hB
  have key : ∀ f : Ω → V, Measurable f → ∫⁻ ω, B.indicator (1 : V → ℝ≥0∞) (f ω) ∂P = P.map f B := fun f hf => by
    rw [← lintegral_indicator_one hB, lintegral_map hi hf]
  have h1 : Tendsto (fun n => ∫⁻ ω, B.indicator (1 : V → ℝ≥0∞) (f n ω) ∂P) atTop (𝓝 (∫⁻ ω, B.indicator (1 : V → ℝ≥0∞) (g ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => hi.comp (hf n)) (fun n => .of_forall fun ω => ?_) (by simp) ?_
    · exact indicator_le_self' (fun _ _ => zero_le) _
    · filter_upwards [h] with ω hω
      exact tendsto_const_nhds.congr' (hω.mono fun n hn => by simp only [hn])
  simp only [key _ (hf _), key _ hg, hμ] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **The rearrangement keeps the law of the record without marks.** -/
theorem rec_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) : P.map (fun ω => Rw' ε a N (path X ω)) = P.map fun ω => Fw a (path X ω) := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  refine law_lim (f := fun n ω => Fw a (zs ε a N n (path X ω))) (fun n => (measurable_Fw a).comp ((measurable_zs ε a N n).comp hpath))
    ((measurable_Rw ε a N).comp hpath) (fun n => ?_) ?_
  · have h1 := Measure.map_map (μ := P) (measurable_Fw a) ((measurable_zs ε a N n).comp hpath)
    have h2 := Measure.map_map (μ := P) (measurable_Fw a) hpath
    have h3 := (law_all hp hX hXm hε ha hN n).2
    exact h1.symm.trans ((congrArg (Measure.map (Fw a)) h3).trans h2)
  · filter_upwards [ae_good hp hX hXm hε ha hN] with ω G
    exact Fw_zs hε ha hN G

end MoT.S33M2
