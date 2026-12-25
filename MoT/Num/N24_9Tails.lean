import MoT.Num.N24_8
import IGBlueprint.Lib.N11_4ShbPth

/-!
# 24.9: two arms of one field which run together have the same tail

`coal`: two banks of one colour in one field which run together after the times `a`, `b` (before their stops) are the same up to their stops. This is the comparison
`core`, `core_stop` of `N24_8Core` for the tails of the two banks; `Tl` is the clock of a tail, and the lemmas on `Tl` carry the local description of a bank to its tail.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Loaded)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N67_1Fin (RealTurn meet_trans ahead_trans not_flat)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- `φ` is the clock of the tail `X.part a 1`, read on the times `[a, 1]` of `X`. -/
structure Tl (X : Curve) (a : ℝ) (φ : ℝ → ℝ) : Prop where
  mem : a ∈ Ico (0 : ℝ) 1
  strict : StrictMonoOn φ (Icc a 1)
  cts : ContinuousOn φ (Icc a 1)
  zero : φ a = 0
  one : φ 1 = 1
  run : ∀ r ∈ Icc a 1, (X.part a 1).run (φ r) = X.run r
  part : ∀ r r' : ℝ, a ≤ r → r ≤ r' → r' ≤ 1 → (X.part a 1).part (φ r) (φ r') = X.part r r'

/-- A curve of positive length has a clock for each tail. -/
theorem exists_tl {X : Curve} (hX : 0 < N1_1.Lc X) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) : ∃ φ, Tl X a φ := by
  have hd : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => X.run (a + (1 - a) * s)) ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have hst : StrictMonoOn κ (Icc 0 1) := hκ.strict fun p q hp hpq hq => by
    have h1 := not_flat hX (a := a + (1 - a) * p) (b := a + (1 - a) * q) (by nlinarith [ha.1]) (by nlinarith) (by nlinarith)
    by_contra! h
    unfold Curve.Nontrivial at h1
    rw [N47_3Fin.trace_part X (by nlinarith [ha.1]) (by nlinarith) (by nlinarith)] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ := h1
    have key : ∀ x ∈ Icc (a + (1 - a) * p) (a + (1 - a) * q), X.run x = X.run (a + (1 - a) * p) := fun x hx => by
      have := h ((x - a) / (1 - a)) ⟨by rw [le_div_iff₀ hd]; linarith [hx.1], by rw [div_le_iff₀ hd]; linarith [hx.2]⟩
      rwa [mul_div_cancel₀ _ hd.ne', add_sub_cancel] at this
    exact hne ((key x hx).trans (key y hy).symm)
  have hl : ∀ r ∈ Icc a 1, (r - a) / (1 - a) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩
  have hb : ∀ r, a + (1 - a) * ((r - a) / (1 - a)) = r := fun r => by rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨fun r => κ ((r - a) / (1 - a)), ha, fun r hr r' hr' h => hst (hl r hr) (hl r' hr') (by gcongr), hκ.cont.comp (by fun_prop) hl,
    by simp [hκ.zero], by simp only [div_self hd.ne', hκ.one], fun r hr => ?_, fun r r' h1 h2 h3 => ?_⟩
  · have := hκ.run _ (hl r hr)
    rw [show a + (1 - a) * ((r - a) / (1 - a)) = r from hb r] at this
    exact this
  · have m1 := hl r ⟨h1, h2.trans h3⟩
    have m2 := hl r' ⟨h1.trans h2, h3⟩
    have hs : Icc ((r - a) / (1 - a)) ((r' - a) / (1 - a)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc m1.1 m2.2
    have hle : (r - a) / (1 - a) ≤ (r' - a) / (1 - a) := by gcongr
    refine (N47_2Fin.part_of (d := X.part a 1) (G := fun s => X.run (a + (1 - a) * s)) hle (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)).trans ?_
    refine N1_2.ofFun_congr fun s _ => ?_
    show X.run _ = X.run _
    congr 1
    field_simp
    ring

namespace Tl

variable {X : Curve} {a : ℝ} {φ : ℝ → ℝ} (h : Tl X a φ)
include h

theorem le_mem {t : ℝ} (ht : t ∈ Ioo a 1) : φ t ∈ Ioo (0 : ℝ) 1 := by
  have m1 : a ∈ Icc a 1 := ⟨le_rfl, h.mem.2.le⟩
  have m2 : (1 : ℝ) ∈ Icc a 1 := ⟨h.mem.2.le, le_rfl⟩
  have m3 := Ioo_subset_Icc_self ht
  exact ⟨h.zero ▸ h.strict m1 m3 ht.1, h.one ▸ h.strict m3 m2 ht.2⟩

theorem surj {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc a 1, φ t = x :=
  intermediate_value_Icc h.mem.2.le h.cts (by rwa [h.zero, h.one])

theorem surj' {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t ∈ Ioo a 1, φ t = x := by
  obtain ⟨t, ht, e⟩ := h.surj (Ioo_subset_Icc_self hx)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h' => hx.1.ne (by rw [← e, ← h', h.zero]), lt_of_le_of_ne ht.2 fun h' => hx.2.ne (by rw [← e, h', h.one])⟩, e⟩

theorem lt {s t : ℝ} (hs : s ∈ Icc a 1) (ht : t ∈ Icc a 1) : φ s < φ t ↔ s < t := h.strict.lt_iff_lt hs ht

theorem len (hX : 0 < N1_1.Lc X) : 0 < N1_1.Lc (X.part a 1) := N11_4Shb.lc_pos (not_flat hX h.mem.1 h.mem.2 le_rfl)

theorem meet {t : ℝ} (ht : t ∈ Ioo a 1) : Meet (X.part a 1) X (φ t) t :=
  ⟨0, ⟨le_rfl, (h.le_mem ht).1⟩, a, ⟨h.mem.1, ht.1⟩, by rw [← h.zero]; exact h.part a t le_rfl ht.1.le ht.2.le⟩

theorem ahead {t : ℝ} (ht : t ∈ Ioo a 1) : Ahead (X.part a 1) X (φ t) t :=
  ⟨1, ⟨(h.le_mem ht).2, le_rfl⟩, 1, ⟨ht.2, le_rfl⟩, by have := h.part t 1 ht.1.le ht.2.le le_rfl; rwa [h.one] at this⟩

/-- The tail runs along the same rays. -/
theorem rides {K : ℝ} {w : Word} {z : ℕ → ℂ} {s : Side} {g : HField} {t : ℝ} (ht : t ∈ Ioo a 1) (hR : Rides K w z s g X t) : Rides K w z s g (X.part a 1) (φ t) := by
  obtain ⟨_, τ, hτ, G⟩ := hR
  refine ⟨_, τ, hτ, Germ.trans (germ_symm ?_) G⟩
  have hε : 0 < min (t - a) (1 - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hs : Icc (t - min (t - a) (1 - t)) (t + min (t - a) (1 - t)) ⊆ Icc a 1 :=
    Icc_subset_Icc (by linarith [min_le_left (t - a) (1 - t)]) (by linarith [min_le_right (t - a) (1 - t)])
  exact ⟨_, hε, φ, rfl, h.cts.mono hs, h.strict.mono hs, fun r hr => congrArg value (h.run r (hs hr))⟩

variable {C : Set Sample} {K : ℝ} {b : Steps} {s : Side} {g : HField}

/-- The tail hits the real line on the same side, after the same number of turns. -/
theorem turn (hX : 0 < N1_1.Lc X) {t y : ℝ} {m : ℕ} {σ : Side} (ht : t ∈ Ioo a 1) (hR : RealTurn C K b s g X t y m σ) : RealTurn C K b s g (X.part a 1) (φ t) y m σ := by
  obtain ⟨r, S, A, t', h1, h2, h3⟩ := hR
  exact ⟨r, S, A, t', meet_trans hX ht.2.le (h.meet ht) h1, ahead_trans hX (h.mem.1.trans ht.1.le) (h.ahead ht) h2, h3⟩

theorem before (hX : 0 < N1_1.Lc X) {t : ℝ} {m : ℕ} {σ : Side} (ht : t ∈ Ioo a 1) (hR : Before C K b s g X t m σ) : Before C K b s g (X.part a 1) (φ t) m σ := by
  obtain ⟨c, hc, h1⟩ := hR
  have m0 : max a c ∈ Icc a 1 := ⟨le_max_left _ _, (max_lt ht.1 hc).le.trans ht.2.le⟩
  refine ⟨φ (max a c), (h.lt m0 (Ioo_subset_Icc_self ht)).2 (max_lt ht.1 hc), fun u hu hu0 x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := h.surj' ⟨hu0, hu.2.trans (h.le_mem ht).2⟩
  have h2 := (h.lt m0 (Ioo_subset_Icc_self hr)).1 hu.1
  have h3 := (h.lt (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht)).1 hu.2
  rw [h.run r (Ioo_subset_Icc_self hr)] at hx
  exact h.turn hX hr (h1 r ⟨(le_max_right _ _).trans_lt h2, h3⟩ (h.mem.1.trans_lt hr.1) x hx)

/-- **The local description** of a bank holds for its tail. -/
theorem loc {w : Word} {z : ℕ → ℂ} {g' : HField} {U : Set ℂ} (L : Local C K w b z s g g' U X) : Local C K w b z s g g' U (X.part a 1) where
  len := h.len L.len
  finish := by have := h.run 1 ⟨h.mem.2.le, le_rfl⟩; rw [h.one] at this; rw [this]; exact L.finish
  sub := (N67_1Fin.part_sub h.mem.1 h.mem.2.le le_rfl).trans L.sub
  ride := fun t ht h1 h2 => by
    obtain ⟨r, hr, rfl⟩ := h.surj' ht
    rw [h.run r (Ioo_subset_Icc_self hr)] at h1 h2
    exact h.rides hr (L.ride r ⟨h.mem.1.trans_lt hr.1, hr.2⟩ h1 h2)
  real := fun t ht y hy hyU => by
    obtain ⟨r, hr, rfl⟩ := h.surj' ht
    rw [h.run r (Ioo_subset_Icc_self hr)] at hy
    obtain ⟨m, σ, h1, h2⟩ := L.real r ⟨h.mem.1.trans_lt hr.1, hr.2⟩ y hy hyU
    exact ⟨m, σ, h.turn L.len hr h1, h.before L.len hr h2⟩

/-- The stop of the tail is the stop of the bank. -/
theorem stops {U : Set ℂ} {Q : ℝ → Prop} {τ : ℝ} (hX : 0 < N1_1.Lc X) (hτ : a < τ) (S : Stops C K b s g U Q X τ) : Stops C K b s g U Q (X.part a 1) (φ τ) where
  time := h.le_mem ⟨hτ, S.time.2⟩
  ex := fun t ht hle y hy hyU => by
    have mτ : τ ∈ Icc a 1 := ⟨hτ.le, S.time.2.le⟩
    obtain ⟨r, hr, rfl⟩ := h.surj' ht
    have mr := Ioo_subset_Icc_self hr
    rw [h.run r mr] at hy
    obtain ⟨m, σ, h1, h2, h3⟩ := S.ex r ⟨h.mem.1.trans_lt hr.1, hr.2⟩ ((h.strict.le_iff_le mr mτ).1 hle) y hy hyU
    exact ⟨m, σ, h.turn hX hr h1, h.before hX hr h2, by rw [← h3]; exact ⟨fun e => h.strict.injOn mr mτ e, fun e => by rw [e]⟩⟩
  real := fun hm => by
    rw [h.run τ ⟨hτ.le, S.time.2.le⟩] at hm ⊢; exact S.real hm

end Tl

variable {C : Set Sample} {K : ℝ} {w : Word} {b : Steps} {z : ℕ → ℂ} {s : Side} {g : HField} {X Y : Curve}
  {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- A curve which does not meet `F` is not stopped at `F`. -/
theorem through_none {X : Curve} {F : Set Sph} (h : ∀ r ∈ Icc (0 : ℝ) 1, X.run r ∉ F) : X.through F = X := by
  have : X.firstTime F = 1 := by
    unfold Curve.firstTime
    rw [show {t ∈ unitInterval | X.run t ∈ F} = ∅ from eq_empty_of_forall_notMem fun t ht => h t ht.1 ht.2, insert_empty_eq, csInf_singleton]
  unfold Curve.through
  rw [this, N60_4Fin.part_all]

/-- **Two banks which run together after `a` and `b` are the same up to their stops.** -/
theorem coal (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q E) (hR : RayGood K w z g) (hX : Local C K w b z s g g univ X) (hY : Local C K w b z s g g univ Y)
    {P : ℝ → Prop} {τ τ' : ℝ} (SX : Stops C K b s g univ P X τ) (SY : Stops C K b s g univ P Y τ') (npX : ∀ r ∈ Icc (0 : ℝ) τ, X.run r ≠ pole) (npY : ∀ r ∈ Icc (0 : ℝ) τ', Y.run r ≠ pole)
    {a a' : ℝ} (ha : a ∈ Ico (0 : ℝ) τ) (ha' : a' ∈ Ico (0 : ℝ) τ') (h : Ahead X Y a a') : X.part a τ = Y.part a' τ' := by
  have hs : Same univ (centeredOut (dual K) g) (centeredOut (dual K) g) := rfl
  obtain ⟨φ, T⟩ := exists_tl hX.len ⟨ha.1, ha.2.trans SX.time.2⟩
  obtain ⟨ψ, T'⟩ := exists_tl hY.len ⟨ha'.1, ha'.2.trans SY.time.2⟩
  obtain ⟨p, hp, q, hq, e⟩ := h
  -- a common start which moves
  obtain ⟨c, hc, c', hc', e1, hne⟩ : ∃ c ∈ Ioc a 1, ∃ c' ∈ Ioc a' 1, X.part a c = Y.part a' c' ∧ X.run c ≠ X.run a := by
    have h1 := not_flat hX.len ha.1 hp.1 hp.2
    unfold Curve.Nontrivial at h1
    rw [N47_3Fin.trace_part X ha.1 hp.1.le hp.2] at h1
    obtain ⟨c, hc, hne⟩ : ∃ c ∈ Icc a p, X.run c ≠ X.run a := by
      by_contra! hn
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h2⟩ := h1
      exact h2 ((hn x hx).trans (hn y hy).symm)
    have hac : a < c := lt_of_le_of_ne hc.1 fun e => hne (by rw [e])
    obtain ⟨c', hc', e2⟩ := N67_1Fin.fwd_cut hX.len ha.1 hq hp e.symm (c := c) ⟨hac, hc.2⟩
    exact ⟨c, ⟨hac, hc.2.trans hp.2⟩, c', ⟨hc'.1, hc'.2.trans hq.2⟩, e2.symm, hne⟩
  have mc : c ∈ Icc a 1 := ⟨hc.1.le, hc.2⟩
  have mc' : c' ∈ Icc a' 1 := ⟨hc'.1.le, hc'.2⟩
  have I0 : ∀ {X : Curve} {a : ℝ} {φ : ℝ → ℝ} (T : Tl X a φ) {c : ℝ}, c ∈ Icc a 1 → φ c ∈ Icc (0 : ℝ) 1 := fun {X a φ} T {c} hc =>
    ⟨T.zero ▸ T.strict.monotoneOn ⟨le_rfl, T.mem.2.le⟩ hc hc.1, T.one ▸ T.strict.monotoneOn hc ⟨T.mem.2.le, le_rfl⟩ hc.2⟩
  have P0 : ∀ {X : Curve} {a : ℝ} {φ : ℝ → ℝ} (T : Tl X a φ) {c : ℝ}, c ∈ Icc a 1 → (X.part a 1).part 0 (φ c) = X.part a c := fun {X a φ} T {c} hc => by
    rw [← T.zero]; exact T.part a c le_rfl hc.1 hc.2
  have h2 := core hk hL hR isOpen_univ hs (T.loc hX) (T'.loc hY) (I0 T mc) (I0 T' mc') (by rw [P0 T mc, P0 T' mc', e1])
    (by rw [T.run c mc, ← T.zero, T.run a ⟨le_rfl, T.mem.2.le⟩]; exact hne)
  have h3 := core_stop hk isOpen_univ hs (T.len hX.len) (T'.len hY.len) (T.stops hX.len ha.2 SX) (T'.stops hY.len ha'.2 SY) h2
  have mτ : τ ∈ Icc a 1 := ⟨ha.2.le, SX.time.2.le⟩
  have mτ' : τ' ∈ Icc a' 1 := ⟨ha'.2.le, SY.time.2.le⟩
  rw [P0 T mτ, P0 T' mτ'] at h3
  have out : ∀ {X : Curve} {a τ : ℝ}, a ∈ Ico (0 : ℝ) τ → τ ≤ 1 → (∀ r ∈ Icc (0 : ℝ) τ, X.run r ≠ pole) → (X.part a τ).through (sph univ)ᶜ = X.part a τ := fun {X a τ} ha hτ hn =>
    through_none fun r hr h4 => by
      have h5 : (X.part a τ).run r ∈ (X.part a τ).trace := mem_image_of_mem _ hr
      rw [N47_3Fin.trace_part X ha.1 ha.2.le hτ] at h5
      obtain ⟨x, hx, e⟩ := h5
      exact h4 ⟨value (X.run x), mem_univ _, by rw [← e]; exact N74_1Full.pt_value (hn x ⟨ha.1.trans hx.1, hx.2⟩)⟩
  rwa [out ha SX.time.2.le npX, out ha' SY.time.2.le npY] at h3

end MoT.Num.N24_9
