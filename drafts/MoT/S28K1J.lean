import MoT.S28K1I

/-!
# Piece 28.K1, proof, part 9: the outward curve, its lift and its two walls

`out S`: the outward curve of a path `S` through the lenses. `exists_ock`: its clock is strict, so that `olift` lifts it. `isConeWall_iff`: its
two cone walls are exactly the two projected lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc Icc_cases)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (proper_deck)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i : ℝ → ℝ} {f g : ℝ → ℂ}

/-- The outward curve of the path `S`. -/
def out (S : ℝ → ℂ) : Curve := ((strip S).map expPacked).rev

theorem flip_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem flip_mem' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 1 - t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem out_cont (H : Run a c T B φ S) : ContinuousOn (fun u => estp S (1 - u)) (Icc 0 1) :=
  (estp_cont H.cS H.top H.bot).comp (by fun_prop) fun _ => flip_mem

theorem out_fun (H : Run a c T B φ S) : out S = Curve.ofFun fun u => estp S (1 - u) := by
  unfold out; rw [H.map_exp]; exact N77_2Fin.rev_fun (estp_cont H.cS H.top H.bot)

/-- The path rests nowhere. -/
theorem no_stop (H : Run a c T B φ S) {s t : ℝ} (hst : s < t) : ∃ x ∈ Icc s t, S x ≠ S s := by
  by_contra! hn
  obtain ⟨χ, hX⟩ := H.exists_ck
  have hs := sig_mem s
  have ht := sig_mem t
  have hlt : Real.sigmoid s < Real.sigmoid t := Real.sigmoid_strictMono hst
  have hsI := Ioo_subset_Icc_self hs
  have htI := Ioo_subset_Icc_self ht
  have h1 := N47_2Fin.no_rest (strip S) (hX.maps hsI) (hX.maps htI) (hX.mono hsI htI hlt) (fun r hr => by
    obtain ⟨u, hu, rfl⟩ := hX.surj ⟨(hX.maps hsI).1.trans hr.1, hr.2.trans (hX.maps htI).2⟩
    have h2 : Real.sigmoid s ≤ u := (hX.mono.le_iff_le hsI hu).1 hr.1
    have h3 : u ≤ Real.sigmoid t := (hX.mono.le_iff_le hu htI).1 hr.2
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le h2, h3.trans_lt ht.2⟩
    have h4 : N29_5Fin.lt u ∈ Icc s t := by
      constructor
      · rw [← lt_sig s]; exact N29_5Fin.lt_strictMono.monotoneOn hs hu' h2
      · rw [← lt_sig t]; exact N29_5Fin.lt_strictMono.monotoneOn hu' ht h3
    rw [hX.run u hu, hX.run _ hsI, stp_mid S hu', stp_sig, hn _ h4]) 1 ⟨zero_le_one, le_rfl⟩
  have h5 := hX.run 1 ⟨zero_le_one, le_rfl⟩
  have h6 := hX.run 0 ⟨le_rfl, zero_le_one⟩
  rw [hX.one, stp_one] at h5
  rw [hX.zero, stp_zero] at h6
  rw [h5, h6] at h1
  have := OnePoint.coe_injective h1
  norm_num at this

/-- `e` is the clock of the outward curve, on the compactified time of the path, and `i` its inverse. -/
structure Ock (S : ℝ → ℂ) (e i : ℝ → ℝ) : Prop where
  ce : ContinuousOn e (Icc 0 1)
  ci : ContinuousOn i (Icc 0 1)
  me : StrictMonoOn e (Icc 0 1)
  mi : StrictMonoOn i (Icc 0 1)
  e0 : e 0 = 0
  e1 : e 1 = 1
  i0 : i 0 = 0
  i1 : i 1 = 1
  te : MapsTo e (Icc 0 1) (Icc 0 1)
  ti : MapsTo i (Icc 0 1) (Icc 0 1)
  ie : ∀ t ∈ Icc (0:ℝ) 1, i (e t) = t
  ei : ∀ t ∈ Icc (0:ℝ) 1, e (i t) = t
  run : ∀ t ∈ Icc (0:ℝ) 1, (out S).run (e t) = estp S (1 - t)

theorem raw_clk {p : RawCurve} (h : ∀ x y : unitInterval, x < y → ∃ z ∈ Icc x y, p z ≠ p x) :
    ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧
      ∀ t : unitInterval, (Curve.ofRaw p).run (E t) = p t := N30_1RawClock.exists_raw_clock h

theorem exists_ock (H : Run a c T B φ S) : ∃ e i, Ock S e i := by
  let p : RawCurve := ⟨fun u => estp S (1 - u), (out_cont H).domRestrict⟩
  have hp : out S = Curve.ofRaw p := by rw [out_fun H, N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := raw_clk (p := p) fun x y hxy => by
    by_contra! hn
    have hxy' : (x : ℝ) < y := hxy
    obtain ⟨x', g1, g2⟩ := exists_between hxy'
    obtain ⟨y', g3, g4⟩ := exists_between g2
    have mx : 1 - x' ∈ Ioo (0:ℝ) 1 := flip_mem' ⟨x.2.1.trans_lt g1, g2.trans_le y.2.2⟩
    have my : 1 - y' ∈ Ioo (0:ℝ) 1 := flip_mem' ⟨(x.2.1.trans_lt g1).trans g3, g4.trans_le y.2.2⟩
    have hl : N29_5Fin.lt (1 - y') < N29_5Fin.lt (1 - x') := N29_5Fin.lt_strictMono my mx (by linarith)
    have key : ∀ s ∈ Icc (N29_5Fin.lt (1 - y')) (N29_5Fin.lt (1 - x')), Complex.exp (S s) = Complex.exp (S (N29_5Fin.lt (1 - y'))) := by
      have h5 : ∀ u ∈ Icc (1 - y') (1 - x'), pt (Complex.exp (S (N29_5Fin.lt u))) = p x := fun u hu => by
        have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨my.1.trans_le hu.1, hu.2.trans_lt mx.2⟩
        have hv : 1 - u ∈ Icc (0:ℝ) 1 := flip_mem (Ioo_subset_Icc_self hu')
        rw [← estp_mid S hu', ← hn ⟨1 - u, hv⟩ ⟨show (x:ℝ) ≤ 1 - u by linarith [hu.2], show 1 - u ≤ (y:ℝ) by linarith [hu.1]⟩]
        show _ = estp S (1 - (1 - u))
        rw [sub_sub_cancel]
      intro s hs
      rw [← N29_5Fin.lt_image_Icc my mx (by linarith)] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      exact OnePoint.coe_injective ((h5 u hu).trans (h5 _ ⟨le_rfl, by linarith⟩).symm)
    obtain ⟨s, hs, hne⟩ := no_stop H hl
    have hc := N29_5Fin.const_of_exp_one (d := fun s => S s - S (N29_5Fin.lt (1 - y'))) isPreconnected_Icc
      (H.cS.sub continuous_const).continuousOn
      (fun s hs => by rw [Complex.exp_sub, key s hs, div_self (Complex.exp_ne_zero _)]) hs ⟨le_rfl, hl.le⟩
    exact hne (sub_left_injective hc)
  rw [← hp] at h5
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have ev : ∀ (K : unitInterval ≃ₜ unitInterval) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1),
      IccExtend h0 (fun x => (K x : ℝ)) t = K ⟨t, ht⟩ := fun K t ht => IccExtend_of_mem _ _ ht
  have h3' : E.symm 0 = 0 := (Homeomorph.symm_apply_eq _).2 h3.symm
  have h4' : E.symm 1 = 1 := (Homeomorph.symm_apply_eq _).2 h4.symm
  refine ⟨IccExtend h0 fun x => (E x : ℝ), IccExtend h0 fun x => (E.symm x : ℝ),
    ((continuous_subtype_val.comp E.continuous).Icc_extend').continuousOn,
    ((continuous_subtype_val.comp E.symm.continuous).Icc_extend').continuousOn, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_,
    ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [ev E s hs, ev E t ht]; exact h1 (show (⟨s, hs⟩ : unitInterval) < ⟨t, ht⟩ from hst)
  · rw [ev E.symm s hs, ev E.symm t ht]; exact h2 (show (⟨s, hs⟩ : unitInterval) < ⟨t, ht⟩ from hst)
  · rw [ev E 0 ⟨le_rfl, h0⟩]; exact congrArg Subtype.val h3
  · rw [ev E 1 ⟨h0, le_rfl⟩]; exact congrArg Subtype.val h4
  · rw [ev E.symm 0 ⟨le_rfl, h0⟩]; exact congrArg Subtype.val h3'
  · rw [ev E.symm 1 ⟨h0, le_rfl⟩]; exact congrArg Subtype.val h4'
  · rw [ev E t ht]; exact (E _).2
  · rw [ev E.symm t ht]; exact (E.symm _).2
  · rw [ev E t ht, ev E.symm _ (E _).2]; exact congrArg Subtype.val (E.symm_apply_apply _)
  · rw [ev E.symm t ht, ev E _ (E.symm _).2]; exact congrArg Subtype.val (E.apply_symm_apply _)
  · rw [ev E t ht]; exact h5 ⟨t, ht⟩

/-- The lift of the outward curve. -/
def olift (S : ℝ → ℂ) (i : ℝ → ℝ) (t : ℝ) : ℂ := S (N29_5Fin.lt (1 - i t))

namespace Ock

variable (h : Ock S e i)
include h

theorem te' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : e t ∈ Ioo (0:ℝ) 1 :=
  ⟨by have := h.me ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1; rwa [h.e0] at this,
    by have := h.me (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2; rwa [h.e1] at this⟩

theorem ti' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : i t ∈ Ioo (0:ℝ) 1 :=
  ⟨by have := h.mi ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1; rwa [h.i0] at this,
    by have := h.mi (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2; rwa [h.i1] at this⟩

theorem run_inv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : (out S).run t = proj (olift S i t) := by
  rw [← h.ei t (Ioo_subset_Icc_self ht), h.run _ (h.ti (Ioo_subset_Icc_self ht)), estp_mid S (flip_mem' (h.ti' ht)),
    h.ei t (Ioo_subset_Icc_self ht)]; rfl

theorem run_zero : (out S).run 0 = pt 0 := by
  rw [← h.e0, h.run 0 ⟨le_rfl, zero_le_one⟩, sub_zero, estp_one]

theorem run_one : (out S).run 1 = pole := by
  rw [← h.e1, h.run 1 ⟨zero_le_one, le_rfl⟩, sub_self, estp_zero]

theorem image_olift : olift S i '' Ioo 0 1 = range S := by
  ext z
  constructor
  · rintro ⟨t, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    have hs := flip_mem' (sig_mem s)
    refine ⟨e (1 - Real.sigmoid s), h.te' hs, ?_⟩
    unfold olift
    rw [h.ie _ (Ioo_subset_Icc_self hs), sub_sub_cancel, lt_sig]

theorem isLift (hS : Continuous S) : IsLift (out S) (olift S i) := by
  refine ⟨hS.comp_continuousOn (N29_5Fin.continuousOn_lt.comp ?_ fun t ht => flip_mem' (h.ti' ht)), fun t ht => h.run_inv ht⟩
  exact continuousOn_const.sub (h.ci.mono Ioo_subset_Icc_self)

end Ock

/-- Two lifts of one curve differ by a sheet. -/
theorem lift_deck {A : Curve} {ℓ ℓ' : ℝ → ℂ} (h : IsLift A ℓ) (h' : IsLift A ℓ') : ∃ n : ℤ, ∀ t ∈ Ioo (0:ℝ) 1, ℓ' t = deck n (ℓ t) := by
  have hm : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he : ∀ t ∈ Ioo (0:ℝ) 1, Complex.exp (ℓ' t) = Complex.exp (ℓ t) := fun t ht =>
    OnePoint.coe_injective ((h'.2 t ht).symm.trans (h.2 t ht))
  obtain ⟨n, hn⟩ := deck_exp (congrArg pt (he _ hm))
  refine ⟨n, fun t ht => ?_⟩
  have hc := N29_5Fin.const_of_exp_one (d := fun t => ℓ' t - ℓ t) isPreconnected_Ioo (h'.1.sub h.1)
    (fun s hs => by rw [Complex.exp_sub, he s hs, div_self (Complex.exp_ne_zero _)]) ht hm
  have hc : ℓ' t - ℓ t = ℓ' (1/2) - ℓ (1/2) := hc
  rw [hn] at hc
  simp only [IGBlueprint.deck] at hc ⊢
  linear_combination hc

/-- The unbounded component on one side. -/
theorem beyond_eq {ℓ : ℝ → ℂ} {s : Side} {U : Set ℂ} (hU : IsComp (ℓ '' Ioo 0 1)ᶜ U)
    (hY : ∃ Y : ℝ, ∀ y ≥ Y, (((-(s.sign * y) : ℝ) : ℂ) * Complex.I) ∈ U) : beyond ℓ s = U := by
  obtain ⟨w, hw, rfl⟩ := hU
  obtain ⟨Y, hY⟩ := hY
  have hcc : ∀ y ≥ Y, connectedComponentIn (ℓ '' Ioo 0 1)ᶜ (((-(s.sign * y) : ℝ) : ℂ) * Complex.I) = connectedComponentIn (ℓ '' Ioo 0 1)ᶜ w :=
    fun y hy => (connectedComponentIn_eq (hY y hy)).symm
  ext z
  constructor
  · rintro ⟨M, hM⟩
    have := hM (max M Y) (le_max_left _ _)
    rwa [hcc _ (le_max_right _ _)] at this
  · intro hz
    exact ⟨Y, fun y hy => by rwa [hcc y hy]⟩

theorem comp_up {R : Set ℂ} (hf : ProperLine f) (hR : range f ⊆ R) (hd : ∀ z ∈ R, z ∉ upSet f) : IsComp Rᶜ (upSet f) :=
  isComp_of hf.sides'.1 ⟨let ⟨Y, h⟩ := hf.sides'.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, hf.sides'.2.2.2.2.1⟩ (fun z hz hR => hd z hR hz)
    (by rw [(frontier_down hf).2]; exact disjoint_compl_right_iff_subset.2 hR)

theorem comp_down {R : Set ℂ} (hf : ProperLine f) (hR : range f ⊆ R) (hd : ∀ z ∈ R, z ∉ downSet f) : IsComp Rᶜ (downSet f) :=
  isComp_of hf.sides'.2.1 ⟨let ⟨Y, h⟩ := hf.sides'.2.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, hf.sides'.2.2.2.2.2.1⟩ (fun z hz hR => hd z hR hz)
    (by rw [(frontier_down hf).1]; exact disjoint_compl_right_iff_subset.2 hR)

theorem walls_in (H : Run a c T B φ S) : range a.pos ⊆ range S ∧ range c.pos ⊆ range S := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨P', hP'⟩ := H.exists_pos W'
  exact ⟨H.on_wall W hP, H.on_wall W' hP'⟩

/-- The side of the closed gap: above the upper wall (left), below the lower wall (right). -/
def bey (a c : Passage) (s : Side) : Set ℂ := s.select (upSet c.pos) (downSet a.pos)

/-- The wall in the logarithmic plane. -/
def lin (a c : Passage) (s : Side) : Passage := s.select c a

theorem wal_lin (s : Side) : wal a c s = pj (lin a c s) := by cases s <;> rfl

theorem lin_proper (H : Str a c) (s : Side) : ProperLine (lin a c s).pos := by cases s <;> [exact H.lc; exact H.la]

theorem beyond_run (H : Run a c T B φ S) {ℓ : ℝ → ℂ} (h : ℓ '' Ioo 0 1 = range S) (s : Side) :
    beyond ℓ s = bey a c s ∧ frontier (bey a c s) = range (lin a c s).pos := by
  cases s
  · refine ⟨beyond_eq ?_ ?_, (frontier_down H.str.lc).2⟩
    · rw [h]; exact comp_up H.str.lc (walls_in H).2 (by rintro _ ⟨s, rfl⟩; exact (H.in_gap s).2)
    · obtain ⟨Y, hY⟩ := H.str.lc.sides'.2.2.2.2.2.2.1
      exact ⟨Y, fun y hy => by have := hY y hy; simpa [Side.sign, bey, Side.select] using this⟩
  · refine ⟨beyond_eq ?_ ?_, (frontier_down H.str.la).1⟩
    · rw [h]; exact comp_down H.str.la (walls_in H).1 (by rintro _ ⟨s, rfl⟩; exact (H.in_gap s).1)
    · obtain ⟨Y, hY⟩ := H.str.la.sides'.2.2.2.2.2.2.2.1
      exact ⟨-Y, fun y hy => by have := hY (-y) (by linarith); simpa [Side.sign, bey, Side.select] using this⟩

end MoT.S28K1
