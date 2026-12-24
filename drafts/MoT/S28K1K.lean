import MoT.S28K1J

/-!
# Piece 28.K1, proof, part 10: the two cone walls

`isConeWall_iff`: the two cone walls of the outward curve are exactly the two projected lines. `clk_lift`: the walls with their clocks.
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

/-- Two proper lines with the same range differ by a change of time. -/
theorem iso_of_range (hf : ProperLine f) (hg : ProperLine g) (h : range f = range g) : ∃ o : ℝ ≃o ℝ, f = g ∘ o := by
  obtain ⟨h1, h2⟩ := clock_on hg (S := univ) hf.cont.continuousOn (fun x _ => h ▸ mem_range_self x)
  set k : ℝ → ℝ := fun x => invFun g (f x) with hk
  have h3 : ∀ x, g (k x) = f x := fun x => h2 x trivial
  have hc : Continuous k := continuousOn_univ.1 h1
  have hi : Injective k := fun x y e => hf.inj (by rw [← h3, ← h3, e])
  have hs : Surjective k := fun y => by
    obtain ⟨x, hx⟩ : g y ∈ range f := h ▸ mem_range_self y
    exact ⟨x, hg.inj ((h3 x).trans hx)⟩
  rcases hc.strictMono_of_inj hi with hm | hm
  · exact ⟨hm.orderIsoOfSurjective k hs, funext fun x => (h3 x).symm⟩
  · exfalso
    have e1 : Complex.re ∘ f = (Complex.re ∘ g) ∘ k := funext fun x => congrArg Complex.re (h3 x).symm
    have h4 : Tendsto k atTop atBot := tendsto_atTop_atBot_of_antitone hm.antitone fun b => (hs b).imp fun x hx => hx.le
    have h5 : Tendsto (Complex.re ∘ f) atTop atBot := e1 ▸ hg.lo.comp h4
    obtain ⟨x, hx, hx'⟩ := ((h5.eventually (eventually_le_atBot 0)).and (hf.hi.eventually (eventually_ge_atTop 1))).exists
    linarith

/-- A curve with a proper simple lift is the projection of the line. -/
theorem curve_of_line (ha : ProperLine a.pos) {w : Curve} {v : ℝ → ℂ} (h0 : w.run 0 = pt 0) (h1 : w.run 1 = pole) (hv : IsLift w v)
    (hi : InjOn v (Ioo 0 1)) (hl : Tendsto (fun t => (v t).re) (𝓝[>] 0) atBot) (hu : Tendsto (fun t => (v t).re) (𝓝[<] 1) atTop)
    {n : ℤ} (hr : v '' Ioo 0 1 = range (deck n ∘ a.pos)) : w = pj a := by
  have sc : Continuous Real.sigmoid := continuous_sigmoid
  have hf : ProperLine fun x => v (Real.sigmoid x) := by
    refine ⟨hv.1.comp_continuous sc sig_mem, fun x y e => Real.sigmoid_strictMono.injective (hi (sig_mem x) (sig_mem y) e), ?_, ?_⟩
    · exact hl.comp (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atBot, .of_forall fun x => (sig_mem x).1⟩)
    · exact hu.comp (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atTop, .of_forall fun x => (sig_mem x).2⟩)
  have hrg : (range fun x => v (Real.sigmoid x)) = range (deck n ∘ a.pos) := by
    rw [← hr]
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, sig_mem x, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨N29_5Fin.lt t, by simp only [sig_lt ht]⟩
  obtain ⟨o, ho⟩ := iso_of_range hf (proper_deck ha n) hrg
  have hb : ProperLine (a.pos ∘ o) := N77_2Fin.proper_time ha o
  have e1 : pj ⟨a.I, a.pos ∘ o, a.arg, 0⟩ = pj a := congrArg (fun x : Curve => x.map expPacked) (N77_2Fin.packed_time ha o rfl)
  rw [← e1, ← N62_7Fin.ofFun_run w, show pj ⟨a.I, a.pos ∘ o, a.arg, 0⟩ = _ from N77_2Fin.exp_fun hb]
  refine N62_7Fin.ofFun_congr (N77_2Fin.exp_arc_cont hb) fun u hu => ?_
  rcases Icc_cases hu with rfl | rfl | h
  · rw [h0, N29_5Fin.lineArc_zero]; simp [expPacked]
  · rw [h1, N29_5Fin.lineArc_one]
    have : pt (1 : ℂ) ≠ pt (-1) := fun h => by have := OnePoint.coe_injective h; norm_num at this
    simp [expPacked, this]
  · have h2 : v u = deck n (a.pos (o (N29_5Fin.lt u))) := by
      have := congrFun ho (N29_5Fin.lt u)
      simpa only [sig_lt h, comp_apply] using this
    rw [show expPacked (pt (lineArc (a.pos ∘ o) u)) = proj ((a.pos ∘ o) (N29_5Fin.lt u)) from N37_4Fin.exp_arc h, hv.2 u h, h2]
    exact (proj_deck n _).symm

/-- The lift of a projected line with its clock. -/
def llift (a : Passage) (i : ℝ → ℝ) (t : ℝ) : ℂ := a.pos (N29_5Fin.lt (i t))

theorem Clk.lift_props (h : Clk a e i) (ha : ProperLine a.pos) : IsLift (pj a) (llift a i) ∧ InjOn (llift a i) (Ioo 0 1) ∧
    Tendsto (fun t => (llift a i t).re) (𝓝[>] 0) atBot ∧ Tendsto (fun t => (llift a i t).re) (𝓝[<] 1) atTop ∧
      llift a i '' Ioo 0 1 = range a.pos := by
  have hm : ∀ t ∈ Ioo (0:ℝ) 1, i t ∈ Ioo (0:ℝ) 1 := fun t ht => h.ti' ht
  have c0 : Tendsto i (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h.ci 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 1)))
      rwa [h.i0, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at this
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using (hm t ht).1
  have c1 : Tendsto i (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h.ci 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 1)))
      rwa [h.i1, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at this
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using (hm t ht).2
  refine ⟨⟨ha.cont.comp_continuousOn (N29_5Fin.continuousOn_lt.comp (h.ci.mono Ioo_subset_Icc_self) hm), fun t ht => h.run_inv ht⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht he
    exact h.mi.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (N29_5Fin.lt_strictMono.injOn (hm s hs) (hm t ht) (ha.inj he))
  · exact ha.lo.comp (N29_5Fin.tendsto_lt_zero.comp c0)
  · exact ha.hi.comp (N29_5Fin.tendsto_lt_one.comp c1)
  · ext z
    constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt s
      exact ⟨e u, h.te' hu, by unfold llift; rw [h.ie u (Ioo_subset_Icc_self hu)]⟩

theorem image_deck {ℓ ℓ' : ℝ → ℂ} {n : ℤ} (h : ∀ t ∈ Ioo (0:ℝ) 1, ℓ' t = deck n (ℓ t)) (hr : ℓ '' Ioo 0 1 = range S) :
    ℓ' '' Ioo 0 1 = range fun s => deck n (S s) := by
  rw [image_congr h, ← image_image (deck n) ℓ, hr, ← range_comp]; rfl

theorem lin_deck (n : ℤ) (s : Side) : (lin (a.translate n) (c.translate n) s).pos = deck n ∘ (lin a c s).pos := by cases s <;> rfl

/-- **The cone walls of the outward curve are the two projected lines.** -/
theorem isConeWall_iff (H : Run a c T B φ S) (s : Side) (w : Curve) : IsConeWall (out S) s w ↔ w = wal a c s := by
  obtain ⟨e, i, hO⟩ := exists_ock H
  have hp := lin_proper H.str s
  constructor
  · rintro ⟨h0, h1, ℓ, v, hℓ, hv, hi, hl, hu, hf⟩
    obtain ⟨n, hn⟩ := lift_deck (hO.isLift H.cS) hℓ
    have H' := H.deck (m := n) (a' := a.translate n) (c' := c.translate n) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      (B' := fun l => B (N36_2Fin.dl l (-n))) fun l _ => by rw [dl_neg]
    have h2 := beyond_run H' (image_deck hn hO.image_olift) s
    rw [h2.1, h2.2, lin_deck] at hf
    rw [wal_lin]
    exact curve_of_line hp h0 h1 hv hi hl hu hf.symm
  · rintro rfl
    obtain ⟨e', i', hC⟩ := exists_clk hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC.lift_props hp
    rw [wal_lin]
    refine ⟨hC.run_zero, hC.run_one, olift S i, llift (lin a c s) i', hO.isLift H.cS, h1, h2, h3, h4, ?_⟩
    rw [h5, (beyond_run H hO.image_olift s).1, (beyond_run H hO.image_olift s).2]

theorem coneWall_out (H : Run a c T B φ S) : coneWall (out S) = wal a c := funext fun s =>
  (isConeWall_iff H s _).1 (Classical.epsilon_spec (p := IsConeWall (out S) s) ⟨_, (isConeWall_iff H s _).2 rfl⟩)

theorem unique_wall (H : Run a c T B φ S) (s : Side) : ∃! w, IsConeWall (out S) s w :=
  ⟨_, (isConeWall_iff H s _).2 rfl, fun w hw => (isConeWall_iff H s w).1 hw⟩

end MoT.S28K1
