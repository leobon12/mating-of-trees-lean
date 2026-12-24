import MoT.SfcTree

/-!
# 24.L1: an interior point is not visited near the ends

Deterministic. A chain of at most `6M` links which starts in a compact set `T` of interior times and stays in `(u, ζ-u)` is a chain
of links of the limit path `e`; the points reached from `T` by such chains form a compact set `A` of interior times (a link of `e`
from an interior time to `0` or `ζ` is impossible, at `ζ` in the colour `j` by (E)). So a link which leaves `(u, ζ-u)` starts in
`A`, and for `u` small no time of `A` is linked to a time near an end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint (Side)

namespace MoT.Pf.S24_L1

open MoT.Sfc

theorem continuous_coord (c : Side) : Continuous (coord c) := by
  cases c
  · exact continuous_fst
  · exact continuous_snd

theorem coord_zero (c : Side) : coord c 0 = 0 := by
  cases c <;> rfl

theorem abs_coord_sub_le (c : Side) (a b : ℝ × ℝ) : |coord c a - coord c b| ≤ dist a b := by
  rw [← Real.dist_eq, Prod.dist_eq]
  cases c
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem eq_or_opp (c j : Side) : c = j ∨ c = j.opp := by
  cases c <;> cases j <;> simp [Side.opp]

/-- **24.L1.** -/
theorem interior_not_near_ends (ζ l : ℝ) (_hl : 0 < l) (j : Side) (M : ℕ)
    (e : ℝ → ℝ × ℝ) (hec : ContinuousOn e (Icc 0 ζ)) (he0 : e 0 = 0) (hej : coord j (e ζ) = l)
    (hei : coord j.opp (e ζ) = 0) (hpos : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s))
    (hE : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord j (e s) ≤ coord j (e u)) → coord j (e s) < l)
    (σ τ un : ℕ → ℝ) (hστ : ∀ n, 0 ≤ σ n ∧ σ n < τ n ∧ τ n ≤ ζ) (hσ : Tendsto σ atTop (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 ζ)) (hu : Tendsto un atTop (𝓝 0))
    (β : ℕ → ℝ → ℂ) (hβσ : ∀ n, ∀ t ∈ Icc 0 (σ n), β n t = β n (σ n)) (hβτ : ∀ n, ∀ t ∈ Icc (τ n) ζ, β n t = β n (τ n))
    (hbσ : ∀ n, ‖β n (σ n)‖ = 1) (hbτ : ∀ n, ‖β n (τ n)‖ = 1)
    (en : ℕ → ℝ → ℝ × ℝ) (_henc : ∀ n, ContinuousOn (en n) (Icc 0 ζ)) (heq : ∀ n, EqOn (en n) e (Icc (un n) (ζ - un n)))
    (hterm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (ζ - un n) ζ, dist (en n t) (e ζ) < ε)
    (hF : ∀ n, ∀ s ∈ Icc (σ n) (τ n), ∀ t ∈ Icc (σ n) (τ n), β n s = β n t → ‖β n s‖ < 1 →
      ∃ m ≤ 6 * M, ∃ p : ℕ → ℝ, p 0 = s ∧ p m = t ∧ (∀ q ≤ m, p q ∈ Icc (σ n) (τ n)) ∧
        ∀ q < m, ∃ c, (p q, p (q + 1)) ∈ treeRel fun v => coord c (en n v))
    (T : Set ℝ) (hT : IsCompact T) (hTζ : T ⊆ Ioo 0 ζ) :
    ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∀ᶠ n in atTop, ∀ t ∈ T, ‖β n t‖ < 1 → β n t ∉ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨1, one_pos, fun u _ => Eventually.of_forall fun n t ht => (notMem_empty t ht).elim⟩
  have hζ : 0 < ζ := by
    obtain ⟨t, ht⟩ := hTne
    exact (hTζ ht).1.trans (hTζ ht).2
  -- the coordinates, extended continuously to the line
  set z : Side → ℝ → ℝ := fun c v => coord c (e (projIcc 0 ζ hζ.le v)) with hzdef
  have hz : ∀ c, Continuous (z c) := fun c =>
    (continuous_coord c).comp ((continuousOn_iff_continuous_domRestrict.1 hec).comp continuous_projIcc)
  have hze : ∀ c, ∀ v ∈ Icc 0 ζ, z c v = coord c (e v) := fun c v hv => by
    simp only [hzdef, projIcc_of_mem hζ.le hv]
  have h0mem : (0 : ℝ) ∈ Icc 0 ζ := left_mem_Icc.2 hζ.le
  have hζmem : ζ ∈ Icc 0 ζ := right_mem_Icc.2 hζ.le
  have hz0 : ∀ c, z c 0 = 0 := fun c => by rw [hze c 0 h0mem, he0, coord_zero]
  have hzj : z j ζ = l := by rw [hze j ζ hζmem, hej]
  have hzi : z j.opp ζ = 0 := by rw [hze j.opp ζ hζmem, hei]
  have hzpos : ∀ c, ∀ v ∈ Ioo 0 ζ, 0 < z c v := fun c v hv => by
    rw [hze c v (Ioo_subset_Icc_self hv)]
    exact hpos c v hv
  -- the times reached from `T` by links of `e`
  set next : Set ℝ → Side → Set ℝ := fun S c => Prod.snd '' ((S ×ˢ Icc 0 ζ) ∩ treeRel (z c)) with hnext
  set A : ℕ → Set ℝ := fun r => Nat.rec T (fun _ S => S ∪ (next S j ∪ next S j.opp)) r with hAdef
  have hA0 : A 0 = T := rfl
  have hAs : ∀ r, A (r + 1) = A r ∪ (next (A r) j ∪ next (A r) j.opp) := fun r => rfl
  have hAmono : Monotone A := monotone_nat_of_le_succ fun r => by
    rw [hAs]
    exact subset_union_left
  have hAc : ∀ r, IsCompact (A r) := by
    intro r
    induction r with
    | zero => exact hT
    | succ r ih =>
      have h : ∀ c, IsCompact (next (A r) c) := fun c =>
        ((ih.prod isCompact_Icc).inter_right (isClosed_treeRel (hz c))).image continuous_snd
      rw [hAs]
      exact ih.union ((h j).union (h j.opp))
  have hAI : ∀ r, A r ⊆ Ioo 0 ζ := by
    intro r
    induction r with
    | zero => exact hTζ
    | succ r ih =>
      have h : ∀ c, next (A r) c ⊆ Ioo 0 ζ := by
        rintro c _ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
        have hxI : x ∈ Ioo 0 ζ := ih hx
        have hyI : y ∈ Icc 0 ζ := hy
        obtain ⟨heqz, hmin⟩ := hxy
        change z c x = z c y at heqz
        change ∀ w ∈ uIcc x y, z c x ≤ z c w at hmin
        change y ∈ Ioo 0 ζ
        refine ⟨lt_of_le_of_ne hyI.1 fun h => ?_, lt_of_le_of_ne hyI.2 fun h => ?_⟩
        · rw [← h, hz0] at heqz
          exact (hzpos c x hxI).ne' heqz
        · rw [h] at heqz hmin
          rcases eq_or_opp c j with hc | hc
          · rw [hc] at heqz hmin
            rw [hzj] at heqz
            have h1 : coord j (e x) < l := by
              refine hE x hxI fun w hw => ?_
              have hwI : w ∈ Icc 0 ζ := ⟨hxI.1.le.trans hw.1, hw.2⟩
              have := hmin w (by rwa [uIcc_of_le hxI.2.le])
              rwa [hze j x (Ioo_subset_Icc_self hxI), hze j w hwI] at this
            rw [← hze j x (Ioo_subset_Icc_self hxI), heqz] at h1
            exact lt_irrefl _ h1
          · rw [hc] at heqz
            rw [hzi] at heqz
            exact (hzpos j.opp x hxI).ne' heqz
      rw [hAs]
      exact union_subset ih (union_subset (h j) (h j.opp))
  set K := A (6 * M) with hKdef
  have hKc : IsCompact K := hAc _
  have hKI : K ⊆ Ioo 0 ζ := hAI _
  have hTK : T ⊆ K := hA0 ▸ hAmono (Nat.zero_le _)
  have hKne : K.Nonempty := hTne.mono hTK
  -- the distance of `K` from the ends and the height of the path on `K`
  obtain ⟨κ, hκ, hκK⟩ : ∃ κ > 0, ∀ x ∈ K, κ ≤ x ∧ x ≤ ζ - κ := by
    obtain ⟨x₀, hx₀, hm⟩ := hKc.exists_isMinOn hKne
      (continuous_id.min (continuous_const.sub continuous_id) : Continuous fun x => min x (ζ - x)).continuousOn
    refine ⟨min x₀ (ζ - x₀), lt_min (hKI hx₀).1 (sub_pos.2 (hKI hx₀).2), fun x hx => ?_⟩
    have h : min x₀ (ζ - x₀) ≤ min x (ζ - x) := hm hx
    exact ⟨h.trans (min_le_left _ _), by linarith [h.trans (min_le_right _ _)]⟩
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > 0, ∀ c, ∀ x ∈ K, μ ≤ z c x := by
    obtain ⟨x₀, hx₀, hm⟩ := hKc.exists_isMinOn hKne ((hz j).min (hz j.opp)).continuousOn
    refine ⟨min (z j x₀) (z j.opp x₀), lt_min (hzpos _ _ (hKI hx₀)) (hzpos _ _ (hKI hx₀)), fun c x hx => ?_⟩
    have h : min (z j x₀) (z j.opp x₀) ≤ min (z j x) (z j.opp x) := hm hx
    rcases eq_or_opp c j with hc | hc
    · rw [hc]; exact h.trans (min_le_left _ _)
    · rw [hc]; exact h.trans (min_le_right _ _)
  -- (E), uniformly on `K`
  obtain ⟨η, hη, hEK⟩ : ∃ η > 0, ∀ x ∈ K, l - η ≤ z j x → ∃ v ∈ Icc x (ζ - η), z j v < z j x := by
    by_contra h
    push Not at h
    have hpos' : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => Nat.one_div_pos_of_nat
    choose x hxK hxl hxmin using fun k : ℕ => h (1 / (k + 1)) (hpos' k)
    obtain ⟨a, haK, φ, hφ, ha⟩ := hKc.tendsto_subseq hxK
    have haI := hKI haK
    have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hzx : Tendsto (fun k => z j (x (φ k))) atTop (𝓝 (z j a)) := (hz j).continuousAt.tendsto.comp ha
    have hal : l ≤ z j a := by
      have h1 : Tendsto (fun k => l - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 l) := by
        simpa using (tendsto_const_nhds (x := l)).sub hε
      exact le_of_tendsto_of_tendsto' h1 hzx fun k => hxl (φ k)
    have hsuf : Ioo a ζ ⊆ {w | z j a ≤ z j w} := by
      intro w hw
      refine le_of_tendsto hzx ?_
      have h1 : ∀ᶠ k in atTop, x (φ k) < w := ha.eventually_lt_const hw.1
      have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < ζ - w := hε.eventually_lt_const (sub_pos.2 hw.2)
      filter_upwards [h1, h2] with k hk1 hk2
      exact hxmin (φ k) w ⟨hk1.le, by linarith⟩
    have hsuf' : Icc a ζ ⊆ {w | z j a ≤ z j w} := by
      rw [← closure_Ioo haI.2.ne]
      exact closure_minimal hsuf (isClosed_le continuous_const (hz j))
    have h1 : coord j (e a) < l := by
      refine hE a haI fun w hw => ?_
      have hwI : w ∈ Icc 0 ζ := ⟨haI.1.le.trans hw.1, hw.2⟩
      have := hsuf' hw
      rwa [mem_ofPred_eq, hze j a (Ioo_subset_Icc_self haI), hze j w hwI] at this
    rw [← hze j a (Ioo_subset_Icc_self haI)] at h1
    exact absurd hal (not_le.2 h1)
  -- the choice of `u₀`
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), (∀ c, z c u < μ) ∧ z j.opp (ζ - u) < μ ∧ l - η / 2 < z j (ζ - u) ∧ u < κ ∧
      u < η / 2 ∧ u < ζ / 2 := by
    have h1 : ∀ c, Tendsto (z c) (𝓝 0) (𝓝 0) := fun c => by
      simpa only [hz0] using (hz c).tendsto 0
    have h2 : ∀ c, Tendsto (fun u => z c (ζ - u)) (𝓝 0) (𝓝 (z c ζ)) := fun c => by
      have h : Continuous fun u : ℝ => z c (ζ - u) := (hz c).comp (continuous_sub_left ζ)
      simpa only [sub_zero] using h.tendsto 0
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), z j u < μ ∧ z j.opp u < μ :=
      ((h1 j).eventually_lt_const hμ).and ((h1 j.opp).eventually_lt_const hμ)
    have h4 : ∀ᶠ u in 𝓝 (0 : ℝ), z j.opp (ζ - u) < μ := (h2 j.opp).eventually_lt_const (by rwa [hzi])
    have h5 : ∀ᶠ u in 𝓝 (0 : ℝ), l - η / 2 < z j (ζ - u) :=
      (h2 j).eventually_const_lt (by rw [hzj]; linarith)
    filter_upwards [h3, h4, h5, eventually_lt_nhds hκ, eventually_lt_nhds (half_pos hη),
      eventually_lt_nhds (half_pos hζ)] with u a3 a4 a5 a6 a7 a8
    refine ⟨fun c => ?_, a4, a5, a6, a7, a8⟩
    rcases eq_or_opp c j with hc | hc
    · rw [hc]; exact a3.1
    · rw [hc]; exact a3.2
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  have hsm : ∀ u, 0 ≤ u → u ≤ δ / 2 → (∀ c, z c u < μ) ∧ z j.opp (ζ - u) < μ ∧ l - η / 2 < z j (ζ - u) ∧ u < κ ∧
      u < η / 2 ∧ u < ζ / 2 := fun u h0 h1 => by
    refine hδs ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
    linarith
  refine ⟨δ / 2, half_pos hδ, fun u hu0 => ?_⟩
  obtain ⟨h0u, huδ⟩ := hu0
  obtain ⟨huμ, huμ', _, huκ, huη, huζ⟩ := hsm u h0u.le huδ
  filter_upwards [hu.eventually_lt_const h0u, hσ.eventually_lt_const hκ,
    hτ.eventually_const_lt (show ζ - κ < ζ by linarith), hterm (η / 2) (half_pos hη)] with n hun hσn hτn htn
  rintro t ht hlt ⟨t', ht', htt⟩
  have htK := hκK t (hTK ht)
  have htI : t ∈ Icc (σ n) (τ n) := ⟨by linarith, by linarith⟩
  have ht'I : t' ∈ Icc 0 ζ := by
    rcases ht' with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  have hbt' : ‖β n t'‖ < 1 := htt ▸ hlt
  have ht'J : t' ∈ Icc (σ n) (τ n) := by
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · rw [hβσ n t' ⟨ht'I.1, h.le⟩, hbσ] at hbt'
      exact lt_irrefl _ hbt'
    · rw [hβτ n t' ⟨h.le, ht'I.2⟩, hbτ] at hbt'
      exact lt_irrefl _ hbt'
  obtain ⟨m, hm, p, hp0, hpm, hpI, hlink⟩ := hF n t htI t' ht'J htt.symm hlt
  have hpI' : ∀ q ≤ m, p q ∈ Icc 0 ζ := fun q hq =>
    ⟨(hστ n).1.trans (hpI q hq).1, (hpI q hq).2.trans (hστ n).2.2⟩
  -- inside `(u, ζ - u)` the paths agree
  have hin : ∀ v, u ≤ v → v ≤ ζ - u → ∀ c, coord c (en n v) = z c v := fun v h1 h2 c => by
    rw [heq n ⟨by linarith, by linarith⟩, hze c v ⟨by linarith, by linarith⟩]
  have key : ∀ q ≤ m, p q ∈ A q ∧ p q ∈ Ioo u (ζ - u) := by
    intro q
    induction q with
    | zero =>
      intro _
      rw [hp0, hA0]
      exact ⟨ht, by linarith, by linarith⟩
    | succ q ih =>
      intro hq
      have hqm : q < m := hq
      obtain ⟨hsA, hsu⟩ := ih hqm.le
      obtain ⟨c, hceq, hcmin⟩ := hlink q hqm
      dsimp only at hceq hcmin
      have hsK : p q ∈ K := hAmono (hqm.le.trans hm) hsA
      have hs' := hpI' (q + 1) hq
      have hs : coord c (en n (p q)) = z c (p q) := hin _ hsu.1.le hsu.2.le c
      have hs'u : p (q + 1) ∈ Ioo u (ζ - u) := by
        refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
        · have h1 := hcmin u (mem_uIcc.2 (Or.inr ⟨h, hsu.1.le⟩))
          rw [hs, hin u le_rfl (by linarith) c] at h1
          exact absurd (h1.trans_lt (huμ c)) (not_lt.2 (hμK c _ hsK))
        · have hmem : ζ - u ∈ uIcc (p q) (p (q + 1)) := mem_uIcc.2 (Or.inl ⟨hsu.2.le, h⟩)
          rcases eq_or_opp c j with hc | hc
          · have hbig : l - η / 2 < coord j (en n (p (q + 1))) := by
              by_cases hs1 : p (q + 1) ≤ ζ - un n
              · rw [heq n ⟨by linarith, hs1⟩, ← hze j _ hs']
                have h1 := (hsm (ζ - p (q + 1)) (by linarith [hs'.2]) (by linarith)).2.2.1
                rwa [sub_sub_cancel] at h1
              · have h1 := htn (p (q + 1)) ⟨(not_le.1 hs1).le, hs'.2⟩
                have h2 := (abs_coord_sub_le j _ _).trans_lt h1
                rw [hej] at h2
                linarith [(abs_lt.1 h2).1]
            rw [hc] at hceq hcmin hs
            rw [hs] at hceq
            obtain ⟨v, hv, hvlt⟩ := hEK _ hsK (by linarith)
            have hvu : v ≤ ζ - u := by linarith [hv.2]
            have h1 := hcmin v (mem_uIcc.2 (Or.inl ⟨hv.1, hvu.trans h⟩))
            rw [hs, hin v (hsu.1.le.trans hv.1) hvu j] at h1
            exact absurd h1 (not_le.2 hvlt)
          · have h1 := hcmin _ hmem
            rw [hs, hin (ζ - u) (by linarith) le_rfl c] at h1
            rw [hc] at h1
            exact absurd (h1.trans_lt huμ') (not_lt.2 (hμK _ _ hsK))
      refine ⟨?_, hs'u⟩
      have hlinke : (p q, p (q + 1)) ∈ treeRel (z c) := by
        have h : ∀ v ∈ uIcc (p q) (p (q + 1)), coord c (en n v) = z c v := fun v hv => by
          have h1 := (ordConnected_Ioo.uIcc_subset hsu hs'u) hv
          exact hin v h1.1.le h1.2.le c
        refine ⟨?_, fun v hv => ?_⟩
        · change z c (p q) = z c (p (q + 1))
          rw [← h _ left_mem_uIcc, ← h _ right_mem_uIcc]
          exact hceq
        · change z c (p q) ≤ z c v
          rw [← h _ left_mem_uIcc, ← h v hv]
          exact hcmin v hv
      have hmem : p (q + 1) ∈ next (A q) c := ⟨(p q, p (q + 1)), ⟨⟨hsA, hs'⟩, hlinke⟩, rfl⟩
      rw [hAs]
      refine Or.inr ?_
      rcases eq_or_opp c j with hc | hc
      · exact Or.inl (hc ▸ hmem)
      · exact Or.inr (hc ▸ hmem)
  have h := (key m le_rfl).2
  rw [hpm] at h
  rcases ht' with h' | h'
  · exact absurd h.1 (not_lt.2 h'.2)
  · exact absurd h.2 (not_lt.2 h'.1)

end MoT.Pf.S24_L1
