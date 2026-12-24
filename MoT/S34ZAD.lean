import MoT.S34ZAB
import MoT.S34ZAC

/-!
# Pieces 34.Z1'a, 34.Z1'c, part D: from a dense set of times to all times

`RatData`: what is known at the times of a dense set `D`. `all_times`: then the net change of the length is `Y_s` at every time `s`.

The proof is shorter than the text (it uses no disks). Let `s < v < T`, `v, T ∈ D`. In the chart at `T` the part of the bank which was there at
time `v` has the length `L + Y_v` minus what is used between `v` and `T`, so at least `L + inf_{[s,T]} Y`. As `v ↓ s` these parts decrease to the
part which was there at time `s`, up to one point (`no_gap`), and points have no length at time `T ∈ D`. So already the bank at `s` beyond the
hits through `T` has at least the length `L + inf_{[s,T]} Y`; now let `T ↓ s`. The upper bound is the same without the last two steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.Anc

variable {γ : ℝ} {x : HField × Curve} {e : Side}

/-! ## The words of part A for `Zip.cutAt` -/

theorem outer_cut (hx : x.2 ∈ Chords) (e : Side) (t u : ℝ≥0) {y : ℝ} (hy : Zip.outer (Zip.capOf x.2) e t < y) :
    Zip.outer (Zip.capOf x.2) e (t + u) < y ↔ Zip.outer (Zip.capOf (Zip.cutAt γ x t).2) e u < img (Zip.capOf x.2) e t y := by
  rw [outer_tail (Zip.capOf_spec hx) e t u hy, outer_congr (cut_cut_all γ hx t u).2.1.1]

theorem img_cut (hx : x.2 ∈ Chords) (e : Side) (t u : ℝ≥0) {y : ℝ} (hy : Zip.outer (Zip.capOf x.2) e (t + u) < y) :
    img (Zip.capOf x.2) e (t + u) y = img (Zip.capOf (Zip.cutAt γ x t).2) e u (img (Zip.capOf x.2) e t y) := by
  rw [img_add (Zip.capOf_spec hx) e t u hy, img_congr (cut_cut_all γ hx t u).2.1.2]

theorem image_Ioc {a : Stage} {c : Curve} (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) {p M : ℝ}
    (hp : img a e t '' Ioi (Zip.outer a e t) = Ioi p) (hM : Zip.outer a e t < M) :
    img a e t '' Ioc (Zip.outer a e t) M = Ioc p (img a e t M) := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : img a e t r ∈ Ioi p := by rw [← hp]; exact mem_image_of_mem _ hr.1
    exact ⟨h1, (img_mono h t e).monotoneOn hr.1 hM hr.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : q ∈ Ioi p := h1
    rw [← hp] at h3
    obtain ⟨r, hr, rfl⟩ := h3
    exact ⟨r, ⟨hr, ((img_mono h t e).le_iff_le hr hM).1 h2⟩, rfl⟩

/-! ## The data -/

/-- What is known at the times of the dense set `D`; `τ u` is the capacity time of `u`, `Y` the process of the side `e`. -/
structure RatData (γ : ℝ) (x : HField × Curve) (e : Side) (τ : ℝ≥0 → ℝ≥0) (Y : ℝ≥0 → ℝ) (D : Set ℝ≥0) : Prop where
  chord : x.2 ∈ Chords
  cont : Continuous τ
  mono : StrictMono τ
  dense : Dense D
  right : ∀ s, Tendsto Y (𝓝[>] s) (𝓝 (Y s))
  /-- the rule of the length for the field after the cut -/
  rule : ∀ v ∈ D, LenRule γ (Zip.cutAt γ x (τ v)).1
  /-- the net change, 34.Z1 -/
  net : ∀ v ∈ D, ∀ y, Zip.outer (Zip.capOf x.2) e (τ v) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
    bankLen γ (Zip.cutAt γ x (τ v)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ v) y)) =
      ENNReal.ofReal ((bankLen γ x.1 e (Ioc 0 y)).toReal + Y v) ∧ 0 ≤ (bankLen γ x.1 e (Ioc 0 y)).toReal + Y v
  /-- the length which is used between `v` and `T`, 33.P4 after the cut -/
  used : ∀ v ∈ D, ∀ T ∈ D, v < T → ∀ m : ℝ, (∀ t ∈ Icc v T, m ≤ Y t) →
    bankLen γ (Zip.cutAt γ x (τ v)).1 e (Ioc 0 (Zip.outer (Zip.capOf (Zip.cutAt γ x (τ v)).2) e (τ T - τ v))) ≤ ENNReal.ofReal (Y v - m)

namespace RatData

variable {τ : ℝ≥0 → ℝ≥0} {Y : ℝ≥0 → ℝ} {D : Set ℝ≥0}

theorem cut_later (H : RatData γ x e τ Y D) {s v : ℝ≥0} (h : s ≤ v) :
    Zip.cutAt γ (Zip.cutAt γ x (τ s)) (τ v - τ s) = Zip.cutAt γ x (τ v) := by
  rw [(cut_cut_all γ H.chord _ _).2.2, add_sub_nn (H.mono.monotone h)]

/-- Times of `D` shortly after `s`. -/
theorem later (H : RatData γ x e τ Y D) (s : ℝ≥0) {A : Set ℝ≥0} (hA : A ∈ 𝓝[>] s) : ∃ v ∈ D, s < v ∧ v ∈ A := by
  obtain ⟨b, hb, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hA
  obtain ⟨v, hv, hvD⟩ := H.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hb)
  exact ⟨v, hvD, hv.1, hs hv⟩

/-- Shortly after `s` little capacity is used. -/
theorem near (H : RatData γ x e τ Y D) (s : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) : ∀ᶠ v in 𝓝[>] s, τ v - τ s < δ := by
  have h1 : Tendsto (fun v => τ v - τ s) (𝓝[>] s) (𝓝 (τ s - τ s)) := ((H.cont.sub continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
  rw [tsub_self] at h1
  exact h1.eventually (Iio_mem_nhds hδ)

theorem near_outer (H : RatData γ x e τ Y D) (s : ℝ≥0) {y : ℝ} (hy : Zip.outer (Zip.capOf x.2) e (τ s) < y) :
    ∀ᶠ v in 𝓝[>] s, Zip.outer (Zip.capOf x.2) e (τ v) < y := by
  obtain ⟨δ, hδ, h1⟩ := outer_later (Zip.capOf_spec H.chord) e (τ s) hy
  filter_upwards [H.near s hδ, self_mem_nhdsWithin] with v hv hsv
  have := h1 _ hv
  rwa [add_sub_nn (H.mono.monotone (le_of_lt hsv))] at this

/-- The length exists at every time. -/
theorem lim (H : RatData γ x e τ Y D) (s : ℝ≥0) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (Zip.cutAt γ x (τ s)).1) (qLen γ (Zip.cutAt γ x (τ s)).1) := by
  have hz : (Zip.cutAt γ x (τ s)).2 ∈ Chords := (cut_cut_all γ H.chord _ 0).1
  have h1 : ∀ n : ℕ, ∃ v ∈ D, s < v ∧ τ v - τ s < 1 / ((n : ℝ≥0) + 1) := fun n =>
    H.later s (H.near s (by positivity))
  choose v hvD hsv hv using h1
  refine lim_of_later hz (u := fun n => τ (v n) - τ s) (fun δ hδ => ?_) (fun e' ε hε => ?_) fun n => ?_
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
    exact ⟨n, (hv n).trans (by rw [← NNReal.coe_lt_coe]; push_cast; exact hn)⟩
  · obtain ⟨δ, hδ, h2⟩ := small_real (Zip.capOf_spec hz) e' hε
    exact ⟨δ, hδ, fun u hu => (h2 u hu).1⟩
  · rw [H.cut_later (hsv n).le]; exact H.rule _ (hvD n)

variable {s : ℝ≥0} {y : ℝ}

/-- The bank at the time `s` beyond the hits through `T`, in the chart at `T`. -/
theorem survive_len (H : RatData γ x e τ Y D) {T : ℝ≥0} (hT : T ∈ D) (hsT : s ≤ T)
    (hy : Zip.outer (Zip.capOf x.2) e (τ T) < y) {p : ℝ}
    (hp : img (Zip.capOf (Zip.cutAt γ x (τ s)).2) e (τ T - τ s) '' Ioi (Zip.outer (Zip.capOf (Zip.cutAt γ x (τ s)).2) e (τ T - τ s)) = Ioi p) :
    Zip.outer (Zip.capOf (Zip.cutAt γ x (τ s)).2) e (τ T - τ s) < img (Zip.capOf x.2) e (τ s) y ∧
    bankLen γ (Zip.cutAt γ x (τ s)).1 e
      (Ioc (Zip.outer (Zip.capOf (Zip.cutAt γ x (τ s)).2) e (τ T - τ s)) (img (Zip.capOf x.2) e (τ s) y)) =
      bankLen γ (Zip.cutAt γ x (τ T)).1 e (Ioc p (img (Zip.capOf x.2) e (τ T) y)) := by
  have hz : (Zip.cutAt γ x (τ s)).2 ∈ Chords := (cut_cut_all γ H.chord _ 0).1
  have hst := H.mono.monotone hsT
  have e1 : τ s + (τ T - τ s) = τ T := add_sub_nn hst
  have hys := (outer_mono (Zip.capOf_spec H.chord) e hst).trans_lt hy
  have h1 := (outer_cut (γ := γ) H.chord e (τ s) (τ T - τ s) hys).1 (by rw [e1]; exact hy)
  have h2 := img_cut (γ := γ) H.chord e (τ s) (τ T - τ s) (y := y) (by rw [e1]; exact hy)
  rw [e1] at h2
  refine ⟨h1, ?_⟩
  have h3 := cut_len hz (H.lim s) (u := τ T - τ s) (by rw [H.cut_later hsT]; exact H.rule T hT) e
    (B := Ioc _ (img (Zip.capOf x.2) e (τ s) y)) (fun r hr => hr.1) measurableSet_Ioc
  rw [h3, H.cut_later hsT, image_Ioc (Zip.capOf_spec hz) e _ hp h1, h2]

theorem finite (H : RatData γ x e τ Y D) (hy : Zip.outer (Zip.capOf x.2) e (τ s) < y) : bankLen γ x.1 e (Ioc 0 y) < ⊤ := by
  obtain ⟨v, hv, -, h1⟩ := H.later s (H.near_outer s hy)
  exact (H.net v hv y h1).1

theorem nonneg (H : RatData γ x e τ Y D) (hy : Zip.outer (Zip.capOf x.2) e (τ s) < y) : 0 ≤ (bankLen γ x.1 e (Ioc 0 y)).toReal + Y s := by
  by_contra hn
  push Not at hn
  have h1 := ((H.right s).const_add (bankLen γ x.1 e (Ioc 0 y)).toReal).eventually (Iio_mem_nhds hn)
  obtain ⟨v, hv, -, h2, h3⟩ := H.later s (h1.and (H.near_outer s hy))
  exact absurd (H.net v hv y h3).2.2 (not_le.2 h2)

/-- **Upper bound.** -/
theorem upper (H : RatData γ x e τ Y D) (hy : Zip.outer (Zip.capOf x.2) e (τ s) < y) :
    bankLen γ (Zip.cutAt γ x (τ s)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ s) y)) ≤
      ENNReal.ofReal ((bankLen γ x.1 e (Ioc 0 y)).toReal + Y s) := by
  have hz : (Zip.cutAt γ x (τ s)).2 ∈ Chords := (cut_cut_all γ H.chord _ 0).1
  set M := img (Zip.capOf x.2) e (τ s) y
  set L := (bankLen γ x.1 e (Ioc 0 y)).toReal
  have key : ∀ n : ℕ, bankLen γ (Zip.cutAt γ x (τ s)).1 e (Ioc (1 / ((n : ℝ) + 1)) M) ≤ ENNReal.ofReal (L + Y s) := by
    intro n
    obtain ⟨δ, hδ, h1⟩ := small_real (Zip.capOf_spec hz) e (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine le_of_forall_gt fun b hb => ?_
    have h2 := (ENNReal.tendsto_ofReal ((H.right s).const_add L)).eventually (Iio_mem_nhds hb)
    obtain ⟨v, hv, hsv, h3, h4, h5⟩ := H.later s (h2.and ((H.near_outer s hy).and (H.near s hδ)))
    obtain ⟨p, hp0, hp⟩ := img_image (Zip.capOf_spec hz) (τ v - τ s) e
    obtain ⟨-, h6⟩ := H.survive_len hv hsv.le h4 hp
    refine lt_of_le_of_lt ?_ h3
    rw [← (H.net v hv y h4).2.1]
    refine (measure_mono (Ioc_subset_Ioc_left (h1 _ h5).1)).trans (h6.le.trans (measure_mono (Ioc_subset_Ioc_left hp0)))
  have hU : Ioc 0 M = ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) M := by
    ext r
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      exact ⟨n, hn, h2⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
  have hmono : Monotone fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) M := fun m n hmn =>
    Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity) (by gcongr))
  rw [hU, hmono.measure_iUnion]
  exact iSup_le key

/-- **Lower bound.** -/
theorem lower (H : RatData γ x e τ Y D) (hy : Zip.outer (Zip.capOf x.2) e (τ s) < y) :
    ENNReal.ofReal ((bankLen γ x.1 e (Ioc 0 y)).toReal + Y s) ≤
      bankLen γ (Zip.cutAt γ x (τ s)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ s) y)) := by
  have hz : (Zip.cutAt γ x (τ s)).2 ∈ Chords := (cut_cut_all γ H.chord _ 0).1
  have hzd := Zip.capOf_spec hz
  set M := img (Zip.capOf x.2) e (τ s) y with hM
  set L := (bankLen γ x.1 e (Ioc 0 y)).toReal with hL
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (L + Y s - ε) ≤ bankLen γ (Zip.cutAt γ x (τ s)).1 e (Ioc 0 M) := by
    intro ε hε
    -- the time `T`
    have h1 := (H.right s).eventually (Ioi_mem_nhds (show Y s - ε < Y s by linarith))
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    have hb' : s < b := hb
    obtain ⟨T, hT, hsT, hTb, hyT⟩ := H.later s (Filter.inter_mem (Ioo_mem_nhdsGT hb') (H.near_outer s hy))
    have hlow : ∀ t, s < t → t ≤ T → Y s - ε ≤ Y t := fun t h2 h3 => le_of_lt (hbs ⟨h2, h3.trans_lt hTb.2⟩)
    obtain ⟨p, hp0, hp⟩ := img_image hzd (τ T - τ s) e
    obtain ⟨h2, h3⟩ := H.survive_len hT hsT.le hyT hp
    refine le_trans ?_ (h3.symm.le.trans (measure_mono (Ioc_subset_Ioc_left (outer_nonneg _ _ _))))
    set N := img (Zip.capOf x.2) e (τ T) y
    set ν := bankLen γ (Zip.cutAt γ x (τ T)).1 e
    -- a little more of the bank at `T`
    have h4 : ∀ p' < p, ENNReal.ofReal (L + Y s - ε) ≤ ν (Ioc p' N) := by
      intro p' hp'
      by_contra hcon
      refine no_gap hzd e hp (V := {u | ∃ v ∈ D, s < v ∧ v < T ∧ u = τ v - τ s}) (fun δ hδ => ?_) hp' le_rfl ?_
      · obtain ⟨v, hv, hsv, h5, h6⟩ := H.later s (Filter.inter_mem (H.near s hδ) (Ioo_mem_nhdsGT hsT))
        exact ⟨_, ⟨v, hv, hsv, h6.2, rfl⟩, h5, tsub_le_tsub_right (H.mono h6.2).le _⟩
      · rintro _ ⟨v, hv, hsv, hvT, rfl⟩ -
        obtain ⟨-, ⟨hη, hW⟩, -⟩ := cut_cut_all γ hz (τ v - τ s) 0
        rw [H.cut_later hsv.le] at hη hW
        have e1 : τ T - τ s - (τ v - τ s) = τ T - τ v := tsub_tsub_tsub_cancel_right (H.mono.monotone hsv.le)
        rw [e1, ← outer_congr hη, show img (tail (Zip.capOf (Zip.cutAt γ x (τ s)).2) (τ v - τ s)) e (τ T - τ v) =
          img (Zip.capOf (Zip.cutAt γ x (τ v)).2) e (τ T - τ v) from funext fun r => (img_congr hW e _ r).symm]
        have hvd : (Zip.cutAt γ x (τ v)).2 ∈ Chords := (cut_cut_all γ H.chord _ 0).1
        obtain ⟨q, hq0, hq⟩ := img_image (Zip.capOf_spec hvd) (τ T - τ v) e
        rw [hq]
        suffices q ≤ p' from fun r hr => this.trans_lt hr.1
        by_contra hqp
        push Not at hqp
        refine hcon (le_trans ?_ (measure_mono (Ioc_subset_Ioc_left hqp.le)))
        obtain ⟨h5, h6⟩ := H.survive_len hT hvT.le hyT hq
        have hyv := (outer_mono (Zip.capOf_spec H.chord) e (H.mono hvT).le).trans_lt hyT
        have hm : ∀ t ∈ Icc v T, Y s - ε ≤ Y t := fun t ht => hlow t (hsv.trans_le ht.1) ht.2
        have h7 := H.used v hv T hT hvT _ hm
        have h8 := (H.net v hv y hyv).2.1
        rw [← h6]
        set o := Zip.outer (Zip.capOf (Zip.cutAt γ x (τ v)).2) e (τ T - τ v)
        have h9 := measure_union_le (μ := bankLen γ (Zip.cutAt γ x (τ v)).1 e) (Ioc 0 o) (Ioc o (img (Zip.capOf x.2) e (τ v) y))
        rw [Ioc_union_Ioc_eq_Ioc (outer_nonneg _ _ _) h5.le, h8] at h9
        have h10 : L + Y s - ε = L + Y v - (Y v - (Y s - ε)) := by ring
        rw [h10, ENNReal.ofReal_sub _ (sub_nonneg.2 (hm v ⟨le_rfl, hvT.le⟩))]
        exact tsub_le_iff_left.2 (h9.trans (add_le_add_left h7 _))
    -- the point `p` has no length
    have h5 : ν {p} = 0 := bank_atom (H.rule T hT) e p
    have h6 : Icc p N = ⋂ n : ℕ, Ioc (p - 1 / ((n : ℝ) + 1)) N := by
      ext r
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hr n => ⟨by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                              linarith [hr.1], hr.2⟩, fun hr => ⟨?_, (hr 0).2⟩⟩
      by_contra hn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hn))
      linarith [(hr n).1]
    have hanti : Antitone fun n : ℕ => Ioc (p - 1 / ((n : ℝ) + 1)) N := fun m n hmn =>
      Ioc_subset_Ioc_left (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
    have hfin : ν (Ioc (p - 1 / (((0 : ℕ) : ℝ) + 1)) N) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ ((measure_mono (t := Iic 0 ∪ Ioc 0 N) fun r hr => ?_).trans (measure_union_le _ _))
      · rw [bank_zero, zero_add, (H.net T hT y hyT).2.1]; exact ENNReal.ofReal_ne_top
      · rcases le_or_gt r 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hr.2⟩
    have h7 : ENNReal.ofReal (L + Y s - ε) ≤ ν (Icc p N) := by
      rw [h6, hanti.measure_iInter (fun n => measurableSet_Ioc.nullMeasurableSet) ⟨0, hfin⟩]
      exact le_iInf fun n => h4 _ (sub_lt_self _ (by positivity))
    refine h7.trans ((measure_mono (t := {p} ∪ Ioc p N) fun r hr => ?_).trans ((measure_union_le _ _).trans (by rw [h5, zero_add])))
    rcases hr.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hr.2⟩
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (L + Y s - ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (L + Y s))) := by
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun ε : ℝ => L + Y s - ε) (𝓝 0) (𝓝 (L + Y s - 0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

end RatData

end MoT.S34ZA
