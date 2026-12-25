import MoT.Num.N23_5e_BankLength

/-! # 23.5, step e: the clock

The capacity time of the point at quantum length `s` is a continuous increasing function of `s`, onto the half-line (`clock_of_lengths`). The
length is finite up to every point and charges every arc, because the banks do; it is infinite in total, because the zipper finds a
point at every length. Conversely, the common length of an arc is the difference of its two readings (`clock_length`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sk11 MoT.N23.Piece

namespace MoT.N23.ChordChaos

/-- Two increasing readings of one interval, both onto, give a continuous clock. -/
theorem exists_clock {L : ℝ → ℝ} {T : ℝ → ℝ≥0} (hL : StrictMonoOn L (Ico 0 1)) (hLi : L '' Ico 0 1 = Ici 0) (hT : StrictMonoOn T (Ico 0 1))
    (hTi : T '' Ico 0 1 = univ) : ∃ τ : ℝ → ℝ≥0, StrictMonoOn τ (Ici 0) ∧ ContinuousOn τ (Ici 0) ∧ τ '' Ici 0 = univ ∧
      ∀ ρ ∈ Ico (0 : ℝ) 1, τ (L ρ) = T ρ := by
  have hex : ∀ s ∈ Ici (0 : ℝ), ∃ ρ ∈ Ico (0 : ℝ) 1, L ρ = s := fun s hs => by rwa [← hLi] at hs
  choose! g hg hLg using hex
  have hgL : ∀ ρ ∈ Ico (0 : ℝ) 1, g (L ρ) = ρ := fun ρ hρ => by
    have : L ρ ∈ Ici (0 : ℝ) := hLi ▸ mem_image_of_mem L hρ
    exact hL.injOn (hg _ this) hρ (hLg _ this)
  have hmono : StrictMonoOn (fun s => T (g s)) (Ici 0) := fun s hs s' hs' h =>
    hT (hg s hs) (hg s' hs') ((hL.lt_iff_lt (hg s hs) (hg s' hs')).1 (by rwa [hLg s hs, hLg s' hs']))
  have hon : (fun s => T (g s)) '' Ici 0 = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨ρ, hρ, rfl⟩ : t ∈ T '' Ico 0 1 := hTi ▸ mem_univ t
    exact ⟨L ρ, hLi ▸ mem_image_of_mem L hρ, congrArg T (hgL ρ hρ)⟩
  refine ⟨fun s => T (g s), hmono, ?_, hon, fun ρ hρ => congrArg T (hgL ρ hρ)⟩
  have hm : Monotone ((Ici (0 : ℝ)).domRestrict fun s => T (g s)) := fun a b hab => hmono.monotoneOn a.2 b.2 hab
  refine continuousOn_iff_continuous_domRestrict.2 (hm.continuous_of_surjective fun t => ?_)
  obtain ⟨s, hs, e⟩ : t ∈ (fun s => T (g s)) '' Ici 0 := hon ▸ mem_univ t
  exact ⟨⟨s, hs⟩, e⟩

/-- **The clock exists** if the chord has a point at every length `n + 1`. -/
theorem clock_of_lengths {γ : ℝ} {x : HField × Curve} (hx : Fine γ x) (hlen : ∀ n : ℕ, ∃ t, AtLength γ (n + 1) x t) :
    ∃ τ, Clock γ x τ := by
  have hd := Zip.capOf_spec hx.drives
  have hc := hx.nice
  obtain ⟨T, hT, hTi, hT0, hTr, hinj, -⟩ := cap_time hd hc
  obtain ⟨t0, q, hq, hm, -⟩ := hlen 0
  obtain ⟨ν, hν⟩ := half_length_of_pieces hc hq hm (hx.edge q hq)
  have hB := bank_of_piece hc (hq .left)
  set v := (q .left).u (Side.left).opp
  set lam := bankLen γ (pieceField γ x.1 (q .left)) (Side.left).opp
  have hbn : ∀ r > 0, lam (Ioc 0 r) = ν (Ioc 0 (v r)) := fun r hr => bank_piece hc hν hq hm .left hr
  have hfin : ∀ r, lam (Ioc 0 r) < ⊤ := fin_bank hm .left
  have hdif := diffuse_bank hm .left
  have hsurj : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ r > 0, v r = ρ := fun ρ hρ => by rwa [← hB.image] at hρ
  have hvm : ∀ r > 0, v r ∈ Ioo (0 : ℝ) 1 := fun r hr => hB.image ▸ mem_image_of_mem _ hr
  have hnf : ∀ ρ ∈ Ico (0 : ℝ) 1, ν (Ioc 0 ρ) < ⊤ := by
    intro ρ hρ
    rcases hρ.1.eq_or_lt with rfl | h0
    · simp
    · obtain ⟨r, hr, rfl⟩ := hsurj ρ ⟨h0, hρ.2⟩
      rw [← hbn r hr]; exact hfin r
  -- the length of the bank as a continuous function
  have h0 : lam (Iic 0) = 0 := by
    show bankLen _ _ _ _ = 0
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
  have hna : NullSingletonClass lam := ⟨hdif.1⟩
  have hloc : ∀ a b : ℝ, lam (Ioc a b) < ⊤ := fun a b => by
    refine (measure_mono (show Ioc a b ⊆ Iic 0 ∪ Ioc 0 b from fun y hy => ?_)).trans_lt
      ((measure_union_le _ _).trans_lt (by rw [h0, zero_add]; exact hfin b))
    rcases le_or_gt y 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hy.2⟩
  have hcont : Continuous fun r => ∫ _ in (0 : ℝ)..r, (1 : ℝ) ∂lam := by
    refine intervalIntegral.continuous_primitive (fun a b => ?_) 0
    rw [intervalIntegrable_iff]
    exact integrableOn_const (hloc _ _).ne
  have hprim : ∀ r ≥ 0, ∫ _ in (0 : ℝ)..r, (1 : ℝ) ∂lam = (lam (Ioc 0 r)).toReal := fun r hr => by
    rw [intervalIntegral.integral_of_le hr]
    simp [Measure.real]
  -- the length on the time of the chord
  set L : ℝ → ℝ := fun ρ => (ν (Ioc 0 ρ)).toReal
  have hL0 : L 0 = 0 := by simp [L]
  have hLv : ∀ r > 0, L (v r) = (lam (Ioc 0 r)).toReal := fun r hr => by rw [hbn r hr]
  have hpos : ∀ r r' : ℝ, 0 ≤ r → r < r' → (lam (Ioc 0 r)).toReal < (lam (Ioc 0 r')).toReal := by
    intro r r' hr hrr
    refine (ENNReal.toReal_lt_toReal (hfin r).ne (hfin r').ne).2 ?_
    have h1 : 0 < lam (Ioo r r') := hdif.2 _ (fun y hy => hr.trans_lt hy.1) isOpen_Ioo (nonempty_Ioo.2 hrr)
    rw [← Ioc_union_Ioc_eq_Ioc hr hrr.le, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    exact ENNReal.lt_add_right (hfin r).ne (h1.trans_le (measure_mono Ioo_subset_Ioc_self)).ne'
  have hL : StrictMonoOn L (Ico 0 1) := by
    intro ρ hρ ρ' hρ' h
    obtain ⟨r', hr', rfl⟩ := hsurj ρ' ⟨hρ.1.trans_lt h, hρ'.2⟩
    rcases hρ.1.eq_or_lt with rfl | h1
    · rw [hL0, hLv r' hr']
      simpa using hpos 0 r' le_rfl hr'
    · obtain ⟨r, hr, rfl⟩ := hsurj ρ ⟨h1, hρ.2⟩
      rw [hLv r hr, hLv r' hr']
      exact hpos r r' hr.le ((hB.mono.lt_iff_lt hr hr').1 h)
  have hLi : L '' Ico 0 1 = Ici 0 := by
    refine Subset.antisymm (image_subset_iff.2 fun _ _ => ENNReal.toReal_nonneg) fun s hs => ?_
    rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | hs0
    · exact ⟨0, ⟨le_rfl, one_pos⟩, hL0⟩
    obtain ⟨n, hn⟩ := exists_nat_ge s
    obtain ⟨t, ht⟩ := hlen n
    obtain ⟨ρ, hρ, -, hρs⟩ := (at_iff hc hq hm hν _ t).1 ht
    obtain ⟨R, hR, rfl⟩ := hsurj ρ hρ
    have hb : s ≤ ∫ _ in (0 : ℝ)..R, (1 : ℝ) ∂lam := by
      rw [hprim R (le_of_lt hR), hbn R hR, hρs, ENNReal.toReal_ofReal (by positivity)]
      linarith
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc (le_of_lt hR) hcont.continuousOn ⟨by simpa using hs0.le, hb⟩
    have hr0 : 0 < r := by
      refine hr.1.lt_of_ne fun e => ?_
      rw [← e] at hrs
      simp at hrs
      exact hs0.ne hrs
    simp only at hrs
    rw [hprim r hr.1] at hrs
    exact ⟨v r, ⟨(hvm r hr0).1.le, (hvm r hr0).2⟩, (hLv r hr0).trans hrs⟩
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_clock hL hLi hT hTi
  refine ⟨τ, by rw [← hL0, h4 0 ⟨le_rfl, one_pos⟩, hT0], h1, h2, h3, fun s hs t => ?_⟩
  rw [at_iff hc hq hm hν]
  constructor
  · rintro ⟨ρ, hρ, e1, e2⟩
    have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
    have e3 : L ρ = s := by show (ν (Ioc 0 ρ)).toReal = s; rw [e2, ENNReal.toReal_ofReal hs.le]
    rw [← e3, h4 ρ hρ']
    rw [hTr ρ hρ'] at e1
    exact (hinj (OnePoint.coe_injective e1)).symm
  · rintro rfl
    obtain ⟨ρ, hρ, rfl⟩ : s ∈ L '' Ico 0 1 := by rw [hLi]; exact hs.le
    have h0ρ : ρ ≠ 0 := by rintro rfl; rw [hL0] at hs; exact lt_irrefl _ hs
    refine ⟨ρ, ⟨hρ.1.lt_of_ne' h0ρ, hρ.2⟩, ?_, (ENNReal.ofReal_toReal (hnf ρ hρ).ne).symm⟩
    rw [h4 ρ hρ]; exact hTr ρ hρ

/-- **The length read by the clock**: the arc between the lengths `a` and `b` has the length `b - a`. -/
theorem clock_length {γ : ℝ} {x : HField × Curve} (hx : Fine γ x) {τ : ℝ → ℝ≥0} (hτ : Clock γ x τ) {ν : Measure ℝ}
    (hν : HalfLength γ x.1 x.2 ν) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ν {t | t ∈ Ioo 0 1 ∧ point x.2 t ∈ tip x.2 '' Ioc (τ a) (τ b)} = ENNReal.ofReal (b - a) := by
  have hd := Zip.capOf_spec hx.drives
  have hc := hx.nice
  obtain ⟨T, hT, hTi, hT0, hTr, hinj, -⟩ := cap_time hd hc
  obtain ⟨q, hq, hm, -⟩ := (hτ.at_len 1 one_pos (τ 1)).2 rfl
  have key : ∀ s : ℝ, 0 ≤ s → ∃ ρ ∈ Ico (0 : ℝ) 1, T ρ = τ s ∧ ν (Ioc 0 ρ) = ENNReal.ofReal s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [hT0, hτ.zero], by simp⟩
    · obtain ⟨ρ, hρ, e1, e2⟩ := (at_iff hc hq hm hν s _).1 ((hτ.at_len s hs (τ s)).2 rfl)
      have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
      rw [hTr ρ hρ'] at e1
      exact ⟨ρ, hρ', hinj (OnePoint.coe_injective e1), e2⟩
  obtain ⟨r, hr, er, nr⟩ := key a ha
  obtain ⟨r', hr', er', nr'⟩ := key b (ha.trans hab)
  have hrr : r ≤ r' := (hT.le_iff_le hr hr').1 (by
    rw [er, er']; exact hτ.mono.monotoneOn ha (ha.trans hab) hab)
  have hset : {t | t ∈ Ioo (0 : ℝ) 1 ∧ point x.2 t ∈ tip x.2 '' Ioc (τ a) (τ b)} = Ioc r r' := by
    have hp : ∀ t ∈ Ico (0 : ℝ) 1, point x.2 t = tip x.2 (T t) := fun t ht => by
      show value (x.2.run t) = _
      rw [hTr t ht]; rfl
    ext t; constructor
    · rintro ⟨ht, u, hu, e⟩
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [hp t ht'] at e
      rw [hinj e, ← er, ← er'] at hu
      exact ⟨(hT.lt_iff_lt hr ht').1 hu.1, (hT.le_iff_le ht' hr').1 hu.2⟩
    · intro ht
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hr.1.trans ht.1.le, ht.2.trans_lt hr'.2⟩
      refine ⟨⟨hr.1.trans_lt ht.1, ht'.2⟩, T t, ⟨?_, ?_⟩, (hp t ht').symm⟩
      · rw [← er]; exact hT hr ht' ht.1
      · rw [← er']; exact hT.monotoneOn ht' hr' ht.2
  rw [hset, ENNReal.ofReal_sub _ ha, ← nr, ← nr', ← Ioc_union_Ioc_eq_Ioc hr.1 hrr,
    measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, ENNReal.add_sub_cancel_left]
  rw [nr]; exact ENNReal.ofReal_ne_top

end MoT.N23.ChordChaos
