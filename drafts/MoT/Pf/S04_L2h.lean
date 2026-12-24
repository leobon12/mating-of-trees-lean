import MoT.Pf.S04_L2g

/-!
# 4.L2 at drift zero, the grid identity and the reversal of the chain

The values at fixed times before and after the last visit of a level, written through the motion killed at zero started
at that level and run backwards from the last visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-! ## Joint measurability -/

lemma meas_W2 : Measurable fun q : ℝ≥0 × Om => W q.2 q.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : Om) => W ω t) cont_W meas_W

lemma meas_Qv {α : Type*} [MeasurableSpace α] {n : ℕ} (p : Fin n → ℝ≥0) {Φ : α × (Fin n → ℝ) → ℝ≥0∞}
    (hΦ : Measurable Φ) {q : α → ℝ≥0} (hq : Measurable q) :
    Measurable fun a => Qv p (fun z => Φ (a, z)) (q a) := by
  have h : Measurable fun r : α × Om => Φ (r.1, fun j => ‖W r.2 (q r.1 + p j)‖) := by
    refine hΦ.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_))
    exact (meas_W2.comp (f := fun r : α × Om => (q r.1 + p j, r.2))
      (((hq.comp measurable_fst).add_const (p j)).prodMk measurable_snd)).norm
  exact Measurable.lintegral_prod_right' (ν := W3) h

/-! ## The reversal of the chain -/

lemma posv_cons (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂posv (n + 1) = ∫⁻ y in Ioi (0:ℝ), ∫⁻ v, F (Fin.cons y v) ∂posv n := by
  have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
    (fun _ => volume.restrict (Ioi (0:ℝ))) 0
  have hsymm : ∀ p : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    show Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 p.1 p.2 = _
    exact Fin.insertNth_zero' p.1 p.2
  have e : ∫⁻ v, F v ∂posv (n + 1)
      = ∫⁻ p, F (Fin.cons p.1 p.2) ∂(volume.restrict (Ioi (0:ℝ))).prod (posv n) := by
    have := (hmp.symm _).lintegral_comp hF
    unfold posv
    rw [← this]
    exact lintegral_congr fun p => by rw [hsymm]
  rw [e]
  exact lintegral_prod _ (hF.comp (meas_cons n)).aemeasurable

lemma posv_rev (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂posv n = ∫⁻ v, F (v ∘ Fin.rev) ∂posv n := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) (fun _ => volume.restrict (Ioi (0:ℝ)))
    (Fin.revPerm : Equiv.Perm (Fin n))
  have e : ∀ v : Fin n → ℝ, MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm v = v ∘ Fin.rev := by
    intro v
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) (Fin.revPerm : Equiv.Perm (Fin n)) v
      (Fin.rev i)
    simpa using this
  have := hmp.lintegral_comp hF
  unfold posv
  rw [← this]
  exact lintegral_congr fun v => by rw [e]

lemma chain_succ (m : ℕ) (d : Fin (m + 1) → ℝ≥0) (x : ℝ) (z : Fin (m + 1) → ℝ) :
    chain (m + 1) d x z = ENNReal.ofReal (k (d 0) x (z 0))
      * ∏ i : Fin m, ENNReal.ofReal (k (d i.succ) (z i.castSucc) (z i.succ)) := by
  unfold chain
  rw [Fin.prod_univ_succ]
  rfl

lemma chain_tail (m : ℕ) (d : Fin m → ℝ≥0) (w : Fin (m + 1) → ℝ) :
    chain m d (w 0) (Fin.tail w) = ∏ i : Fin m, ENNReal.ofReal (k (d i) (w i.castSucc) (w i.succ)) := by
  unfold chain
  rw [Fin.cons_self_tail]
  rfl

lemma measurable_links (m : ℕ) (d : Fin m → ℝ≥0) :
    Measurable fun w : Fin (m + 1) → ℝ => ∏ i : Fin m, ENNReal.ofReal (k (d i) (w i.castSucc) (w i.succ)) := by
  refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
  exact measurable_k.comp (f := fun w : Fin (m + 1) → ℝ => (d i, w i.castSucc, w i.succ)) (by fun_prop)

lemma vlast_last {m : ℕ} (x : ℝ) (v : Fin (m + 1) → ℝ) : vlast x v = v (Fin.last m) := by
  unfold vlast
  rw [← Fin.succ_last, Fin.cons_succ]

/-- The chain from a first passage up to a level is the chain from the level down to the first passage. -/
lemma rev_chain (m : ℕ) (d0 q : ℝ≥0) (e : Fin m → ℝ≥0) (b : ℝ) {Ψ : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (u d0 y)
        * K m (e ∘ Fin.rev) y (fun v => ENNReal.ofReal (k q (vlast y v) b) * Ψ (Fin.cons y v))
      = K (m + 1) (Fin.cons q e) b (fun z => Ψ (z ∘ Fin.rev) * ENNReal.ofReal (u d0 (vlast b z))) := by
  have hum : Measurable fun y : ℝ => ENNReal.ofReal (u d0 y) :=
    ENNReal.measurable_ofReal.comp (measurable_u.comp (f := fun y : ℝ => (d0, y)) (by fun_prop))
  have hkm : Measurable fun y : ℝ => ENNReal.ofReal (k q y b) :=
    ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (q, y, b)) (by fun_prop))
  set F : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (u d0 (w 0))
    * (∏ i : Fin m, ENNReal.ofReal (k (e i.rev) (w i.castSucc) (w i.succ)))
    * (ENNReal.ofReal (k q (w (Fin.last m)) b) * Ψ w) with hF
  have hFm : Measurable F :=
    ((hum.comp (measurable_pi_apply 0)).mul (measurable_links m (e ∘ Fin.rev))).mul
      ((hkm.comp (measurable_pi_apply (Fin.last m))).mul hΨ)
  have hL : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (u d0 y)
        * K m (e ∘ Fin.rev) y (fun v => ENNReal.ofReal (k q (vlast y v) b) * Ψ (Fin.cons y v))
      = ∫⁻ w, F w ∂posv (m + 1) := by
    rw [posv_cons m hFm]
    refine lintegral_congr fun y => ?_
    have hm1 : Measurable fun v : Fin m → ℝ => ENNReal.ofReal (k q (vlast y v) b) * Ψ (Fin.cons y v) :=
      (hkm.comp (meas_vlast y)).mul (hΨ.comp ((meas_cons m).comp (f := fun v : Fin m → ℝ => (y, v)) (by fun_prop)))
    rw [K_pi m _ y hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    have h1 := chain_tail m (e ∘ Fin.rev) (Fin.cons y v)
    simp only [Fin.cons_zero, Fin.tail_cons] at h1
    have h2 : (Fin.cons y v : Fin (m + 1) → ℝ) (Fin.last m) = vlast y v := rfl
    simp only [hF, Fin.cons_zero, h1, h2, Function.comp_apply]
    ring
  have hG : Measurable fun z : Fin (m + 1) → ℝ => Ψ (z ∘ Fin.rev) * ENNReal.ofReal (u d0 (vlast b z)) :=
    (hΨ.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).mul (hum.comp (meas_vlast b))
  rw [hL, K_pi (m + 1) _ b hG, posv_rev (m + 1) ((measurable_chain _ _ _).fun_mul hG)]
  refine lintegral_congr fun w => ?_
  have h1 : (w ∘ Fin.rev) ∘ Fin.rev = w := funext fun i => by simp
  have h2 : vlast b (w ∘ Fin.rev) = w 0 := by
    rw [vlast_last]; simp
  have h3 : ∏ i : Fin m, ENNReal.ofReal
        (k (e i) ((w ∘ Fin.rev) i.castSucc) ((w ∘ Fin.rev) i.succ))
      = ∏ i : Fin m, ENNReal.ofReal (k (e i.rev) (w i.castSucc) (w i.succ)) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ, k_symm]
  have h4 : (w ∘ Fin.rev) 0 = w (Fin.last m) := by simp
  simp only [chain_succ, Fin.cons_zero, Fin.cons_succ, h1, h2, h3, h4, hF, k_symm q b]
  ring

/-! ## The grid identity -/

/-- The times `lo - τ i` in increasing order, as increments. -/
def dn (m : ℕ) (lo : ℝ≥0) (e : Fin (m + 1) → ℝ≥0) : Fin (m + 1) → ℝ≥0 :=
  Fin.cons (lo - ∑ i, e i) (Fin.tail e ∘ Fin.rev)

lemma sum_Iic_fin {m : ℕ} (f : Fin (m + 1) → ℝ≥0) (i : Fin m) :
    ∑ j ∈ Finset.Iic i.succ, f j = ∑ j ∈ Finset.Iic i.castSucc, f j + f i.succ := by
  have h : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hn : i.succ ∉ Finset.Iic i.castSucc := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h, Finset.sum_insert hn, add_comm]

lemma sum_dn (m : ℕ) (lo : ℝ≥0) (e : Fin (m + 1) → ℝ≥0) (h : ∑ i, e i ≤ lo) (i : Fin (m + 1)) :
    ∑ j ∈ Finset.Iic i, dn m lo e j + ∑ j ∈ Finset.Iic i.rev, e j = lo := by
  induction i using Fin.induction with
  | zero =>
    have h0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext j; simp
    have h1 : Finset.Iic (Fin.rev (0 : Fin (m + 1))) = Finset.univ := by
      ext j; simp [Fin.le_last]
    rw [h0, h1, Finset.sum_singleton]
    exact tsub_add_cancel_of_le h
  | succ i ih =>
    have e1 : dn m lo e i.succ = e i.rev.succ := by simp [dn, Fin.tail]
    rw [sum_Iic_fin, e1, Fin.rev_succ]
    rw [Fin.rev_castSucc, sum_Iic_fin] at ih
    refine Eq.trans ?_ ih
    abel

lemma sum_dn_total (m : ℕ) (lo : ℝ≥0) (e : Fin (m + 1) → ℝ≥0) (h : ∑ i, e i ≤ lo) :
    ∑ j, dn m lo e j = lo - e 0 := by
  have h1 := sum_dn m lo e h (Fin.last m)
  have h2 : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
  have h3 : Finset.Iic (Fin.rev (Fin.last m)) = {0} := by
    ext j; simp
  rw [h2, h3, Finset.sum_singleton] at h1
  exact eq_tsub_of_add_eq h1

/-- The integrand of the grid identity, in terms of the motion on the line. -/
def Jg (m n : ℕ) (e : Fin (m + 1) → ℝ≥0) (p : Fin n → ℝ≥0) (b : ℝ)
    (Φ : (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (lo t1 r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (alive b (∑ i, e i + (r - lo))).indicator (fun ω =>
      ENNReal.ofReal (u (lo - ∑ i, e i) (b + ω (∑ i, e i + (r - lo))))
        * Qv p (fun z => Φ (fun i => b + ω (∑ j ∈ Finset.Iic i, e j + (r - lo)), z)) (t1 - r)) ω ∂wiener

theorem grid {m n : ℕ} (e : Fin (m + 1) → ℝ≥0) (he : ∀ i, e i ≠ 0) {b : ℝ} (hb : 0 < b) {lo hi t1 : ℝ≥0}
    (hlo : ∑ i, e i < lo) (hlh : lo ≤ hi) (ht : hi < t1) (dp : Fin n → ℝ≥0) (hdp : ∀ i, dp i ≠ 0)
    (p : Fin n → ℝ≥0) (hp : ∀ i, ∑ j ∈ Finset.Iic i, dp j = p i)
    {Φ : (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) (hΦ1 : ∀ x, Φ x ≤ 1) :
    ∫⁻ ω, (lastIn b lo hi).indicator (fun y : Path =>
        Φ (fun i => y (lo - ∑ j ∈ Finset.Iic i, e j), fun j => y (t1 + p j) - b)) (rpath 0 ω) ∂W3
      = ∫⁻ r in Ioc (lo:ℝ) hi, Jg m n e p b Φ lo t1 r.toNNReal := by
  set M := ∑ i, e i with hM
  set d := dn m lo e with hd
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact (tsub_pos_of_lt hlo).ne'
    | succ i => simpa [hd, dn, Fin.tail] using he _
  set A := ∑ i, d i with hA
  have hAv : A = lo - e 0 := sum_dn_total m lo e hlo.le
  have he0M : e 0 ≤ M := Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ 0)
  have he0lo : e 0 ≤ lo := he0M.trans hlo.le
  have hAlo : A < lo := by
    rw [hAv]; exact tsub_lt_self (lt_of_le_of_lt zero_le hlo) (pos_iff_ne_zero.2 (he 0))
  have hA0 : A ≠ 0 := by
    rw [hAv]; exact (tsub_pos_of_lt (lt_of_le_of_lt he0M hlo)).ne'
  have hAhi : A ≤ hi := hAlo.le.trans hlh
  have hAt : A ≤ t1 := hAhi.trans ht.le
  set x : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun v => v ∘ Fin.rev with hx
  have hxm : Measurable x := measurable_pi_iff.2 fun i => measurable_pi_apply _
  set Ψ : (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q => Φ (x q.1, q.2) with hΨ
  have hΨm : Measurable Ψ := hΦ.comp ((hxm.comp measurable_fst).prodMk measurable_snd)
  -- the values before `lo` in increasing order of time
  have hpre : ∀ y : Path, (fun i => y (lo - ∑ j ∈ Finset.Iic i, e j)) = x (fun i => y (∑ j ∈ Finset.Iic i, d j)) := by
    intro y
    funext i
    simp only [hx, Function.comp_apply]
    refine congrArg y ?_
    have h := sum_dn m lo e hlo.le i.rev
    rw [Fin.rev_rev] at h
    exact (eq_tsub_of_add_eq h).symm
  set F : Om × Om → ℝ≥0∞ := fun ω => (lastIn b (lo - A) (hi - A)).indicator (fun y : Path =>
      Ψ (rval (m + 1) d 0 ω.1, fun j => y (t1 - A + p j) - b)) (rpath (0 + W ω.1 A) ω.2) with hF
  have hFm : Measurable F := by
    have hr2 : Measurable fun ω : Om × Om => rpath (0 + W ω.1 A) ω.2 :=
      meas_path fun _ => ((measurable_const.add ((meas_W _).comp measurable_fst)).add
        ((meas_W _).comp measurable_snd)).norm
    have hf : Measurable fun q : Om × Path => (lastIn b (lo - A) (hi - A)).indicator (fun y : Path =>
        Ψ (rval (m + 1) d 0 q.1, fun j => y (t1 - A + p j) - b)) q.2 := by
      have h1 : Measurable fun q : Om × Path => Ψ (rval (m + 1) d 0 q.1, fun j => q.2 (t1 - A + p j) - b) :=
        hΨm.comp (((meas_rval _ _ _).comp measurable_fst).prodMk
          (measurable_pi_iff.2 fun j => ((meas_ev _).comp measurable_snd).sub_const b))
      exact h1.indicator ((meas_lastIn _ _ _).preimage measurable_snd)
    exact hf.comp (measurable_fst.prodMk hr2)
  have hsplit : ∀ ω, (lastIn b lo hi).indicator (fun y : Path =>
        Φ (fun i => y (lo - ∑ j ∈ Finset.Iic i, e j), fun j => y (t1 + p j) - b)) (rpath 0 ω)
      = F (stp3 A ω, shf3 A ω) := by
    intro ω
    have hpath : ∀ v, rpath 0 ω (A + v) = rpath (0 + W (stp3 A ω) A) (shf3 A ω) v := fun v => by
      simp only [rpath_apply, W_stp, W_split A]
    have hh : ∀ s, A ≤ s → (rpath 0 ω ∈ hits b s ↔ rpath (0 + W (stp3 A ω) A) (shf3 A ω) ∈ hits b (s - A)) := by
      intro s hs
      constructor
      · rintro ⟨v, hv, ev⟩
        have hAv' : A ≤ v := hs.trans hv.le
        refine ⟨v - A, tsub_lt_tsub_right_of_le hs hv, ?_⟩
        rwa [← hpath, add_tsub_cancel_of_le hAv']
      · rintro ⟨v, hv, ev⟩
        refine ⟨A + v, ?_, by rwa [hpath]⟩
        calc s = A + (s - A) := (add_tsub_cancel_of_le hs).symm
          _ < A + v := by gcongr
    have hiff : rpath 0 ω ∈ lastIn b lo hi
        ↔ rpath (0 + W (stp3 A ω) A) (shf3 A ω) ∈ lastIn b (lo - A) (hi - A) :=
      and_congr (hh lo hAlo.le) (not_congr (hh hi hAhi))
    have hv : Φ (fun i => rpath 0 ω (lo - ∑ j ∈ Finset.Iic i, e j), fun j => rpath 0 ω (t1 + p j) - b)
        = Ψ (rval (m + 1) d 0 (stp3 A ω), fun j => rpath (0 + W (stp3 A ω) A) (shf3 A ω) (t1 - A + p j) - b) := by
      have h1 : rval (m + 1) d 0 (stp3 A ω) = fun i => rpath 0 ω (∑ j ∈ Finset.Iic i, d j) := by
        funext i
        have hle : ∑ j ∈ Finset.Iic i, d j ≤ A := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simp only [rval, rpath_apply]
        congr 2
        unfold W stp3
        simp [min_eq_left hle]
      have h2 : (fun j => rpath (0 + W (stp3 A ω) A) (shf3 A ω) (t1 - A + p j) - b)
          = fun j => rpath 0 ω (t1 + p j) - b := funext fun j => by
        rw [← hpath, ← add_assoc, add_tsub_cancel_of_le hAt]
      simp only [hΨ, h1, h2]
      rw [hpre (rpath 0 ω)]
    simp only [hF]
    by_cases hω : rpath 0 ω ∈ lastIn b lo hi
    · rw [indicator_of_mem hω, indicator_of_mem (hiff.1 hω)]
      exact hv
    · rw [indicator_of_notMem hω, indicator_of_notMem (mt hiff.2 hω)]
  -- the law after time `A`
  set E : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun v => ∫⁻ q in Ioc ((lo - A : ℝ≥0) : ℝ) (hi - A : ℝ≥0),
    ENNReal.ofReal (k q.toNNReal (vlast 0 v) b / (2 * vlast 0 v))
      * Qv p (fun z => Ψ (v, z)) (t1 - A - q.toNNReal) with hE
  have hker : Measurable fun q : (Fin (m + 1) → ℝ) × ℝ => k q.2.toNNReal (vlast 0 q.1) b := by
    exact measurable_k.comp (f := fun q : (Fin (m + 1) → ℝ) × ℝ => (q.2.toNNReal, vlast 0 q.1, b))
      ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (((meas_vlast 0).comp measurable_fst).prodMk measurable_const))
  have hQm : Measurable fun q : (Fin (m + 1) → ℝ) × ℝ =>
      Qv p (fun z => Ψ (q.1, z)) (t1 - A - q.2.toNNReal) :=
    meas_Qv p (α := (Fin (m + 1) → ℝ) × ℝ) (Φ := fun a => Ψ (a.1.1, a.2))
      (hΨm.comp (f := fun a : ((Fin (m + 1) → ℝ) × ℝ) × (Fin n → ℝ) => (a.1.1, a.2)) (by fun_prop))
      (measurable_const.sub (measurable_real_toNNReal.comp measurable_snd))
  have hEm : Measurable E := by
    have h : Measurable fun q : (Fin (m + 1) → ℝ) × ℝ =>
        ENNReal.ofReal (k q.2.toNNReal (vlast 0 q.1) b / (2 * vlast 0 q.1))
          * Qv p (fun z => Ψ (q.1, z)) (t1 - A - q.2.toNNReal) :=
      (ENNReal.measurable_ofReal.comp (hker.div (((meas_vlast 0).comp measurable_fst).const_mul 2))).mul hQm
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc ((lo - A : ℝ≥0) : ℝ) (hi - A : ℝ≥0))) h
  have hvl : ∀ ω, vlast 0 (rval (m + 1) d 0 ω) = ‖(0:E3) + W ω A‖ := by
    intro ω
    have : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
    rw [vlast_last]
    simp only [rval, this, hA]
  have hmain : ∫⁻ ω, ∫⁻ ω', F (stp3 A ω, ω') ∂W3 ∂W3 = ∫⁻ ω, E (rval (m + 1) d 0 ω) ∂W3 := by
    refine lintegral_congr_ae ((G_ae_ne hA0 (0 : E3) (b := 0)).mono fun ω hω => ?_)
    have hpos : 0 < ‖(0:E3) + W ω A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hω)
    have h1 : rval (m + 1) d 0 (stp3 A ω) = rval (m + 1) d 0 ω := by
      funext i
      have hle : ∑ j ∈ Finset.Iic i, d j ≤ A := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      simp only [rval]
      congr 2
      unfold W stp3
      simp [min_eq_left hle]
    have h2 := last_from (x := ‖(0:E3) + W ω A‖) (b := b) hb hpos (a := 0 + W ω A) rfl (s1 := lo - A) (s2 := hi - A)
      (t1 := t1 - A) (tsub_pos_of_lt hAlo).ne' (tsub_le_tsub_right hlh A) (tsub_lt_tsub_right_of_le hAhi ht)
      dp hdp p hp (H := fun z => Ψ (rval (m + 1) d 0 ω, z))
      (hΨm.comp measurable_prodMk_left) (fun z => hΦ1 _)
    simp only [hF, W_stp, h1]
    rw [h2, hE]
    simp only [hvl]
  simp only [hsplit]
  rw [markov3 A hFm, hmain, rad_fdd (m + 1) d hd0 (0 : E3) hEm, norm_zero]
  -- unfold the first step
  have hstep : KR (m + 1) d 0 E = ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (u (lo - M) y)
      * K m (Fin.tail e ∘ Fin.rev) y (fun v => ∫⁻ r in Ioc (lo:ℝ) hi,
          ENNReal.ofReal (k (r.toNNReal - A) (vlast y v) b)
            * Qv p (fun z => Ψ (Fin.cons y v, z)) (t1 - r.toNNReal)) := by
    simp only [KR]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0:ℝ) < y := hy
    have hd1 : d 0 = lo - M := rfl
    have hd2 : Fin.tail d = Fin.tail e ∘ Fin.rev := by rw [hd]; unfold dn; rw [Fin.tail_cons]
    have hEy : Measurable fun v : Fin m → ℝ => E (Fin.cons y v) :=
      hEm.comp ((meas_cons m).comp (f := fun v : Fin m → ℝ => (y, v)) (by fun_prop))
    rw [hd1, hd2, KR_eq m _ hy0 hEy]
    have hc : ENNReal.ofReal (rho (lo - M) 0 y) * ENNReal.ofReal y⁻¹
        = ENNReal.ofReal (u (lo - M) y) * 2 := by
      rw [rho, if_pos rfl, ← ENNReal.ofReal_mul (by
          exact mul_nonneg (mul_nonneg zero_le_two (u_nonneg _ hy0.le)) hy0.le),
        show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
        ← ENNReal.ofReal_mul (u_nonneg _ hy0.le)]
      congr 1
      have := hy0.ne'
      field_simp
    rw [← mul_assoc, hc, mul_assoc]
    congr 1
    have h2 : (2:ℝ≥0∞) * K m (Fin.tail e ∘ Fin.rev) y
          (fun v => E (Fin.cons y v) * ENNReal.ofReal (vlast y v))
        = K m (Fin.tail e ∘ Fin.rev) y (fun v => 2 * (E (Fin.cons y v) * ENNReal.ofReal (vlast y v))) := by
      have hm1 : Measurable fun v : Fin m → ℝ => E (Fin.cons y v) * ENNReal.ofReal (vlast y v) :=
        hEy.mul (ENNReal.measurable_ofReal.comp (meas_vlast y))
      rw [K_pi m _ y hm1, K_pi m _ y (hm1.const_mul 2), ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact lintegral_congr fun v => by ring
    rw [h2]
    refine K_congr m _ hy0 fun v _ hv => ?_
    have hvl' : vlast 0 (Fin.cons y v : Fin (m + 1) → ℝ) = vlast y v := vlast_cons 0 y v
    simp only [hE, hvl']
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    -- shift the time variable
    have hshift := (measurePreserving_sub_right (volume : Measure ℝ) (A:ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight (A:ℝ)).measurableEmbedding
      (fun q => 2 * (ENNReal.ofReal (k q.toNNReal (vlast y v) b / (2 * vlast y v))
        * Qv p (fun z => Ψ (Fin.cons y v, z)) (t1 - A - q.toNNReal) * ENNReal.ofReal (vlast y v)))
      (Ioc ((lo - A : ℝ≥0) : ℝ) (hi - A : ℝ≥0))
    have hpre' : (fun r => r - (A:ℝ)) ⁻¹' Ioc ((lo - A : ℝ≥0) : ℝ) (hi - A : ℝ≥0) = Ioc (lo:ℝ) hi := by
      ext r
      simp only [mem_preimage, mem_Ioc, NNReal.coe_sub hAlo.le, NNReal.coe_sub hAhi, sub_lt_sub_iff_right,
        sub_le_sub_iff_right]
    rw [← hshift, hpre']
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 : 0 ≤ r := (lo.coe_nonneg).trans hr.1.le
    have hAr : A ≤ r.toNNReal := (hAlo.le).trans ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1.le)
    have hrt : r.toNNReal ≤ t1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht.le
    have e1 : (r - (A:ℝ)).toNNReal = r.toNNReal - A := by
      have h : r - (A:ℝ) = ((r.toNNReal - A : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hAr, Real.coe_toNNReal r hr0]
      rw [h, Real.toNNReal_coe]
    have e2 : t1 - A - (r.toNNReal - A) = t1 - r.toNNReal := by
      rw [tsub_tsub, add_tsub_cancel_of_le hAr]
    have e3 : (2:ℝ≥0∞) * ENNReal.ofReal (k (r.toNNReal - A) (vlast y v) b / (2 * vlast y v))
        * ENNReal.ofReal (vlast y v) = ENNReal.ofReal (k (r.toNNReal - A) (vlast y v) b) := by
      have h0 := k_nonneg (r.toNNReal - A) hv.le hb.le
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two
          (div_nonneg h0 (mul_nonneg zero_le_two hv.le)))]
      congr 1
      have := hv.ne'
      field_simp
    simp only [e1, e2]
    rw [← e3]
    ring
  rw [hstep]
  -- exchange the time integral with the chain
  set G : ℝ × (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (k (q.1.toNNReal - A) (q.2 (Fin.last m)) b) * Qv p (fun z => Ψ (q.2, z)) (t1 - q.1.toNNReal) with hG
  have hGm : Measurable G := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ?_
    · exact measurable_k.comp (f := fun q : ℝ × (Fin (m + 1) → ℝ) => (q.1.toNNReal - A, q.2 (Fin.last m), b))
        (((measurable_real_toNNReal.comp measurable_fst).sub_const A).prodMk
          (((measurable_pi_apply _).comp measurable_snd).prodMk measurable_const))
    · exact meas_Qv p (α := ℝ × (Fin (m + 1) → ℝ)) (Φ := fun a => Ψ (a.1.2, a.2))
        (hΨm.comp (f := fun a : (ℝ × (Fin (m + 1) → ℝ)) × (Fin n → ℝ) => (a.1.2, a.2)) (by fun_prop))
        (measurable_const.sub (measurable_real_toNNReal.comp measurable_fst))
  set c : ℝ → (Fin m → ℝ) → ℝ≥0∞ := fun y v => chain m (Fin.tail e ∘ Fin.rev) y v with hc
  have hrhs : ∀ r ∈ Ioc (lo:ℝ) hi, Jg m n e p b Φ lo t1 r.toNNReal
      = ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (u (lo - M) y)
          * K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v)) := by
    intro r hr
    have hr0 : 0 ≤ r := (lo.coe_nonneg).trans hr.1.le
    have hlr : lo ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1.le
    set q : ℝ≥0 := r.toNNReal - A with hq
    set δ : ℝ≥0 := r.toNNReal - lo with hδ
    have hqδ : q = e 0 + δ := by
      have h1 : A + e 0 = lo := by rw [hAv]; exact tsub_add_cancel_of_le he0lo
      have h2 : lo + δ = r.toNNReal := add_tsub_cancel_of_le hlr
      have h3 : A + (e 0 + δ) = r.toNNReal := by rw [← add_assoc, h1, h2]
      rw [hq, ← h3, add_tsub_cancel_left]
    have hq0 : q ≠ 0 := (tsub_pos_of_lt (hAlo.trans_le hlr)).ne'
    set Ψr : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun w => Qv p (fun z => Ψ (w, z)) (t1 - r.toNNReal) with hΨr
    have hΨrm : Measurable Ψr := meas_Qv p hΨm measurable_const
    have h1 : ∀ y : ℝ, K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v))
        = K m (Fin.tail e ∘ Fin.rev) y (fun v => ENNReal.ofReal (k q (vlast y v) b) * Ψr (Fin.cons y v)) :=
      fun y => by
        refine congrArg _ (funext fun v => ?_)
        rfl
    simp only [h1]
    rw [rev_chain m (lo - M) q (Fin.tail e) b hΨrm]
    have hcons : ∀ i, (Fin.cons q (Fin.tail e) : Fin (m + 1) → ℝ≥0) i ≠ 0 := by
      intro i
      induction i using Fin.cases with
      | zero => simpa using hq0
      | succ i => simpa [Fin.tail] using he _
    have hsum : ∀ i : Fin (m + 1), ∑ j ∈ Finset.Iic i, (Fin.cons q (Fin.tail e) : Fin (m + 1) → ℝ≥0) j
        = ∑ j ∈ Finset.Iic i, e j + δ := by
      intro i
      induction i using Fin.induction with
      | zero =>
        have h0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext j; simp
        rw [h0, Finset.sum_singleton, Finset.sum_singleton, Fin.cons_zero, hqδ]
      | succ i ih =>
        rw [sum_Iic_fin, sum_Iic_fin, ih, Fin.cons_succ]
        show _ + e i.succ = _
        abel
    have htot : ∑ i, (Fin.cons q (Fin.tail e) : Fin (m + 1) → ℝ≥0) i = M + δ := by
      have : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [← this, hsum, this]
    have hum : Measurable fun y : ℝ => ENNReal.ofReal (u (lo - M) y) :=
      ENNReal.measurable_ofReal.comp (measurable_u.comp (f := fun y : ℝ => (lo - M, y)) (by fun_prop))
    set Γ : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun z => Ψr (z ∘ Fin.rev) * ENNReal.ofReal (u (lo - M) (vlast b z)) with hΓ
    have hΓm : Measurable Γ :=
      (hΨrm.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).mul (hum.comp (meas_vlast b))
    have hkf := killed_fdd (m + 1) (Fin.cons q (Fin.tail e)) hcons hb (Φ := fun a => Γ a.1) (hΓm.comp measurable_fst)
    simp only [lintegral_const, measure_univ, mul_one, htot] at hkf
    rw [← hkf]
    unfold Jg
    rw [← hM, ← hδ]
    refine lintegral_congr fun ω => ?_
    refine congrFun (congrArg _ (funext fun ω => ?_)) ω
    have hv : val (m + 1) (Fin.cons q (Fin.tail e)) b ω = fun i => b + ω (∑ j ∈ Finset.Iic i, e j + δ) :=
      funext fun i => by simp only [val, hsum]
    have hvlast : vlast b (val (m + 1) (Fin.cons q (Fin.tail e)) b ω) = b + ω (M + δ) := by
      have : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [vlast_last, hv]
      simp only [this, hM]
    have hxx : x ((val (m + 1) (Fin.cons q (Fin.tail e)) b ω) ∘ Fin.rev)
        = val (m + 1) (Fin.cons q (Fin.tail e)) b ω := funext fun i => by simp [hx]
    simp only [hΓ, hvlast]
    rw [mul_comm]
    congr 1
    simp only [hΨr, hΨ, hxx]
    rw [hv]
  rw [setLIntegral_congr_fun measurableSet_Ioc hrhs]
  have hum : Measurable fun y : ℝ => ENNReal.ofReal (u (lo - M) y) :=
    ENNReal.measurable_ofReal.comp (measurable_u.comp (f := fun y : ℝ => (lo - M, y)) (by fun_prop))
  have hGy : ∀ y : ℝ, Measurable fun a : ℝ × (Fin m → ℝ) => G (a.1, Fin.cons y a.2) := fun y =>
    hGm.comp (measurable_fst.prodMk ((meas_cons m).comp (f := fun a : ℝ × (Fin m → ℝ) => (y, a.2)) (by fun_prop)))
  have hlin : ∀ y : ℝ, K m (Fin.tail e ∘ Fin.rev) y (fun v => ∫⁻ r in Ioc (lo:ℝ) hi,
        ENNReal.ofReal (k (r.toNNReal - A) (vlast y v) b) * Qv p (fun z => Ψ (Fin.cons y v, z)) (t1 - r.toNNReal))
      = ∫⁻ r in Ioc (lo:ℝ) hi, K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v)) := fun y => by
    exact K_lintegral (volume.restrict (Ioc (lo:ℝ) hi)) m _ y (f := fun a => G (a.1, Fin.cons y a.2)) (hGy y)
  simp only [hlin]
  have hKm : Measurable fun a : ℝ × ℝ => K m (Fin.tail e ∘ Fin.rev) a.2 (fun v => G (a.1, Fin.cons a.2 v)) := by
    have hΘ : Measurable fun a : (ℝ × ℝ) × (Fin m → ℝ) => G (a.1.1, Fin.cons a.1.2 a.2) :=
      hGm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((meas_cons m).comp (f := fun a : (ℝ × ℝ) × (Fin m → ℝ) => (a.1.2, a.2)) (by fun_prop)))
    exact (meas_K (α := ℝ × ℝ) m (Fin.tail e ∘ Fin.rev) hΘ).comp (f := fun a : ℝ × ℝ => (a, a.2)) (by fun_prop)
  have hsw : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (u (lo - M) y)
        * ∫⁻ r in Ioc (lo:ℝ) hi, K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v))
      = ∫⁻ y in Ioi (0:ℝ), ∫⁻ r in Ioc (lo:ℝ) hi, ENNReal.ofReal (u (lo - M) y)
        * K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v)) :=
    lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [hsw]
  exact lintegral_lintegral_swap (f := fun y r => ENNReal.ofReal (u (lo - M) y)
    * K m (Fin.tail e ∘ Fin.rev) y (fun v => G (r, Fin.cons y v)))
    ((hum.comp measurable_fst).mul (hKm.comp measurable_swap)).aemeasurable

end MoT.Pf.S04_L2
