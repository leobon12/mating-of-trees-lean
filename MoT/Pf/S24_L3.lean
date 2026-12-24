import MoT.Pf.S24_L1
import MoT.Pf.S24_L2
import MoT.Pf.S24_L3Aux

/-!
# 24.L3: uniform convergence of the curves

(R) at a sequence of small `u` which tends to zero slowly enough gives conformal maps `f n` of domains `C n`, containing the disk
away from `ρ`, with `f n ∘ α = β n` there. No constant limit, by (M) and the absence of atoms. At a point `x ≠ ρ` of the circle
`f n` has a limit of modulus one: its cluster values are limits of `β n t` with `α t = x`, by 24.L1 on the circle, and by (N) there
are finitely many of them, while the cluster set is connected. So 24.L2 applies. Away from `α⁻¹ ρ` the convergence of `β n` is that
of `f n`; near it, the image of `f n` near `x` is open and closed in the disk near `φ x`, so it contains it, and (M') and the
injectivity exclude another limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate

namespace MoT.Pf.S24_L3

open IGBlueprint (Side)
open MoT.Sfc

/-! ### The theorem -/

/-- **24.L3.** -/
theorem uniform_convergence (ζ l : ℝ) (hl : 0 < l) (j : Side) (M : ℕ) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (e : ℝ → ℝ × ℝ) (hec : ContinuousOn e (Icc 0 ζ)) (he0 : e 0 = 0) (hej : coord j (e ζ) = l)
    (hei : coord j.opp (e ζ) = 0) (hpos : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s))
    (hE : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord j (e s) ≤ coord j (e u)) → coord j (e s) < l)
    (α : ℝ → ℂ) (hαc : ContinuousOn α (Icc 0 ζ)) (hαs : α '' Icc 0 ζ = closedBall 0 1) (hα0 : α 0 = ρ) (hαζ : α ζ = ρ)
    (hα1 : volume {t ∈ Icc 0 ζ | ‖α t‖ = 1} = 0)
    (hN : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → {t ∈ Icc 0 ζ | α t = x}.Finite)
    (σ τ un : ℕ → ℝ) (hστ : ∀ n, 0 ≤ σ n ∧ σ n < τ n ∧ τ n ≤ ζ) (hσ : Tendsto σ atTop (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 ζ)) (hu : Tendsto un atTop (𝓝 0))
    (β : ℕ → ℝ → ℂ) (hβc : ∀ n, ContinuousOn (β n) (Icc 0 ζ)) (hβs : ∀ n, β n '' Icc (σ n) (τ n) = closedBall 0 1)
    (hβσ : ∀ n, ∀ t ∈ Icc 0 (σ n), β n t = β n (σ n)) (hβτ : ∀ n, ∀ t ∈ Icc (τ n) ζ, β n t = β n (τ n))
    (hbσ : ∀ n, ‖β n (σ n)‖ = 1) (hbτ : ∀ n, ‖β n (τ n)‖ = 1)
    (en : ℕ → ℝ → ℝ × ℝ) (henc : ∀ n, ContinuousOn (en n) (Icc 0 ζ)) (heq : ∀ n, EqOn (en n) e (Icc (un n) (ζ - un n)))
    (hterm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (ζ - un n) ζ, dist (en n t) (e ζ) < ε)
    (hF : ∀ n, ∀ s ∈ Icc (σ n) (τ n), ∀ t ∈ Icc (σ n) (τ n), β n s = β n t → ‖β n s‖ < 1 →
      ∃ m ≤ 6 * M, ∃ p : ℕ → ℝ, p 0 = s ∧ p m = t ∧ (∀ q ≤ m, p q ∈ Icc (σ n) (τ n)) ∧
        ∀ q < m, ∃ c, (p q, p (q + 1)) ∈ treeRel fun v => coord c (en n v))
    (Us : Set ℝ) (hUs : ∀ δ > 0, ∃ u ∈ Us, u ∈ Ioo 0 δ)
    (hR : ∀ u ∈ Us, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1 \ α '' (Icc 0 u ∪ Icc (ζ - u) ζ),
      ∃ z' ∈ ball (0 : ℂ) 1 \ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ), ∃ φ : ℂ → ℂ,
        let C := connectedComponentIn (ball (0 : ℂ) 1 \ α '' (Icc 0 u ∪ Icc (ζ - u) ζ)) z
        let C' := connectedComponentIn (ball (0 : ℂ) 1 \ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ)) z'
        DifferentiableOn ℂ φ C ∧ BijOn φ C C' ∧ (∀ t ∈ Icc 0 ζ, α t ∈ C ↔ β n t ∈ C') ∧
          ∀ t ∈ Icc 0 ζ, α t ∈ C → φ (α t) = β n t)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : ∀ x : ℂ, μ {x} = 0)
    (hM : ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ t in σ n..τ n, g (β n t)) atTop (𝓝 (∫ z, g z ∂μ)))
    (hM' : ∀ n, Icc (σ n) (τ n) ⊆ closure {t ∈ Icc (σ n) (τ n) | ‖β n t‖ < 1}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      TendstoUniformlyOn (fun k => β (ψ k)) (fun t => mob a c (α t)) atTop (Icc 0 ζ) ∧
      Tendsto (fun k => β (ψ k) (σ (ψ k))) atTop (𝓝 (mob a c ρ)) ∧
      Tendsto (fun k => β (ψ k) (τ (ψ k))) atTop (𝓝 (mob a c ρ)) ∧
      ∀ g : ℂ → ℝ, Continuous g → ∫ z, g z ∂μ = ∫ t in 0..ζ, g (mob a c (α t)) := by
  set D : Set ℂ := ball 0 1 with hD
  have hDo : IsOpen D := isOpen_ball
  have hζ : 0 < ζ := by
    have h1 : ρ ∈ α '' Icc 0 ζ := hαs ▸ mem_closedBall_zero_iff.2 hρ.le
    obtain ⟨t, ht, _⟩ := h1
    refine lt_of_le_of_ne (ht.1.trans ht.2) fun h => ?_
    have h2 : α '' Icc 0 ζ = {ρ} := by rw [← h, Icc_self, image_singleton, hα0]
    have h3 : (0 : ℂ) ∈ α '' Icc 0 ζ := hαs ▸ mem_closedBall_self zero_le_one
    rw [h2, mem_singleton_iff] at h3
    rw [← h3, norm_zero] at hρ
    exact zero_ne_one hρ
  have h0mem : (0 : ℝ) ∈ Icc 0 ζ := left_mem_Icc.2 hζ.le
  have hζmem : ζ ∈ Icc 0 ζ := right_mem_Icc.2 hζ.le
  have hα_le : ∀ t ∈ Icc 0 ζ, ‖α t‖ ≤ 1 := fun t ht =>
    mem_closedBall_zero_iff.1 (hαs ▸ mem_image_of_mem α ht)
  have hsub : ∀ n, Icc (σ n) (τ n) ⊆ Icc 0 ζ := fun n => Icc_subset_Icc (hστ n).1 (hστ n).2.2
  have hβ_le : ∀ n, ∀ t ∈ Icc 0 ζ, ‖β n t‖ ≤ 1 := by
    intro n t ht
    rcases lt_or_ge t (σ n) with h | h
    · rw [hβσ n t ⟨ht.1, h.le⟩, hbσ]
    rcases lt_or_ge (τ n) t with h' | h'
    · rw [hβτ n t ⟨h'.le, ht.2⟩, hbτ]
    exact mem_closedBall_zero_iff.1 (hβs n ▸ mem_image_of_mem (β n) ⟨h, h'⟩)
  -- the compact sets of times away from `ρ`
  set T : ℝ → Set ℝ := fun δ => Icc 0 ζ ∩ α ⁻¹' (closedBall 0 1 \ ball ρ δ) with hTdef
  have hTc : ∀ δ, IsCompact (T δ) := fun δ =>
    isCompact_Icc.of_isClosed_subset
      (hαc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closedBall.sdiff isOpen_ball)) inter_subset_left
  have hTI : ∀ δ > 0, T δ ⊆ Ioo 0 ζ := by
    intro δ hδ t ht
    refine ⟨lt_of_le_of_ne ht.1.1 fun h => ?_, lt_of_le_of_ne ht.1.2 fun h => ?_⟩
    · exact ht.2.2 (by rw [← h, hα0]; exact mem_ball_self hδ)
    · exact ht.2.2 (by rw [h, hαζ]; exact mem_ball_self hδ)
  -- the choice of `u` for one `k`
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k < 1 := fun k => by
    rw [hεdef]
    dsimp only
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hε00 : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun k => ?_
    simp only [hεdef, Nat.cast_add, Nat.cast_one, add_assoc]
    norm_num
  have hends : ∀ η > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), α '' (Icc 0 u ∪ Icc (ζ - u) ζ) ∩ D ⊆ ball ρ η := by
    intro η hη
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousWithinAt_iff.1 (hαc 0 h0mem) η hη
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousWithinAt_iff.1 (hαc ζ hζmem) η hη
    rw [hα0] at h1
    rw [hαζ] at h2
    have h3 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < min (min d1 d2) ζ :=
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (lt_min (lt_min hd1 hd2) hζ))
    filter_upwards [h3, self_mem_nhdsWithin] with u hu' hu0
    have hu1 : u < d1 := hu'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hu2 : u < d2 := hu'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have huζ : u < ζ := hu'.trans_le (min_le_right _ _)
    rintro _ ⟨⟨t, ht, rfl⟩, _⟩
    rcases ht with ht | ht
    · refine h1 ⟨ht.1, ht.2.trans huζ.le⟩ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hu1
    · refine h2 ⟨by linarith [ht.1], ht.2⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
  have hstep : ∀ k : ℕ, ∃ u ∈ Us, u < ε k ∧ u < ζ ∧ α '' (Icc 0 u ∪ Icc (ζ - u) ζ) ∩ D ⊆ ball ρ (ε k) ∧
      ∀ᶠ n in atTop, (∀ z ∈ D \ α '' (Icc 0 u ∪ Icc (ζ - u) ζ),
        ∃ z' ∈ D \ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ), ∃ φ : ℂ → ℂ,
          let C := connectedComponentIn (D \ α '' (Icc 0 u ∪ Icc (ζ - u) ζ)) z
          let C' := connectedComponentIn (D \ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ)) z'
          DifferentiableOn ℂ φ C ∧ BijOn φ C C' ∧ (∀ t ∈ Icc 0 ζ, α t ∈ C ↔ β n t ∈ C') ∧
            ∀ t ∈ Icc 0 ζ, α t ∈ C → φ (α t) = β n t) ∧
        ∀ t ∈ T (ε k), ‖β n t‖ < 1 → β n t ∉ β n '' (Icc 0 u ∪ Icc (ζ - u) ζ) := by
    intro k
    obtain ⟨u₀, hu₀, hL1⟩ := MoT.Pf.S24_L1.interior_not_near_ends ζ l hl j M e hec he0 hej hei hpos hE σ τ un hστ hσ hτ hu
      β hβσ hβτ hbσ hbτ en henc heq hterm hF (T (ε k)) (hTc _) (hTI _ (hε0 k))
    obtain ⟨d, hd, hds⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hends (ε k) (hε0 k))
    obtain ⟨u, huU, huI'⟩ := hUs (min (min (min u₀ (ε k)) d) ζ) (lt_min (lt_min (lt_min hu₀ (hε0 k)) hd) hζ)
    have huζ' : u < ζ := huI'.2.trans_le (min_le_right _ _)
    have huI : u ∈ Ioo 0 (min (min u₀ (ε k)) d) := ⟨huI'.1, huI'.2.trans_le (min_le_left _ _)⟩
    have h1 : u < u₀ := huI.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : u < ε k := huI.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : u < d := huI.2.trans_le (min_le_right _ _)
    exact ⟨u, huU, h2, huζ', hds ⟨huI.1, h3⟩, (hR u huU).and (hL1 u ⟨huI.1, h1.le⟩)⟩
  choose u huU huε huζ huα hev using hstep
  choose N hN' using fun k => eventually_atTop.1 (hev k)
  -- the diagonal choice
  obtain ⟨κ, hκ, hκN⟩ : ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∃ n₀, ∀ n ≥ n₀, N (κ n) ≤ n := by
    refine ⟨fun n => Nat.findGreatest (fun k => N k ≤ n) n, ?_, N 0, fun n hn => ?_⟩
    · refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (N k), eventually_ge_atTop k] with n h1 h2
      exact Nat.le_findGreatest (P := fun k => N k ≤ n) h2 h1
    · exact Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  obtain ⟨n₀, hn₀⟩ := hκN
  -- the maps
  set K : ℕ → Set ℂ := fun n => α '' (Icc 0 (u (κ (n + n₀))) ∪ Icc (ζ - u (κ (n + n₀))) ζ) with hKdef
  set K' : ℕ → Set ℂ := fun n => β (n + n₀) '' (Icc 0 (u (κ (n + n₀))) ∪ Icc (ζ - u (κ (n + n₀))) ζ) with hK'def
  set η : ℕ → ℝ := fun n => ε (κ (n + n₀)) with hηdef
  have hη0 : Tendsto η atTop (𝓝 0) := hε00.comp (hκ.comp (tendsto_add_atTop_nat n₀))
  have hsubE : ∀ k, Icc 0 (u k) ∪ Icc (ζ - u k) ζ ⊆ Icc 0 ζ := fun k =>
    union_subset (Icc_subset_Icc le_rfl (huζ k).le) (Icc_subset_Icc (sub_nonneg.2 (huζ k).le) le_rfl)
  have hK'c : ∀ n, IsClosed (K' n) := fun n =>
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn ((hβc _).mono (hsubE _))).isClosed
  have hKc : ∀ n, IsClosed (K n) := fun n =>
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hαc.mono (hsubE _))).isClosed
  set C : ℕ → Set ℂ := fun n => connectedComponentIn (D \ K n) 0 with hCdef
  have hcap : ∀ n, D \ closedBall ρ (η n) ⊆ C n ∧ (0 : ℂ) ∈ D \ K n := by
    intro n
    have h1 : D \ closedBall ρ (η n) ⊆ D \ K n := fun z hz =>
      ⟨hz.1, fun h => hz.2 (ball_subset_closedBall (huα _ ⟨h, hz.1⟩))⟩
    have h0 : (0 : ℂ) ∈ D \ closedBall ρ (η n) := by
      refine ⟨mem_ball_self one_pos, fun h => ?_⟩
      rw [mem_closedBall, dist_zero_left, hρ] at h
      exact (not_le.2 (hε1 _)) h
    exact ⟨(isPreconnected_cap hρ (hε1 _)).subset_connectedComponentIn h0 h1, h1 h0⟩
  have hdata : ∀ n, ∃ z' ∈ D \ K' n, ∃ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (C n) ∧ BijOn φ (C n) (connectedComponentIn (D \ K' n) z') ∧
        (∀ t ∈ Icc 0 ζ, α t ∈ C n ↔ β (n + n₀) t ∈ connectedComponentIn (D \ K' n) z') ∧
        ∀ t ∈ Icc 0 ζ, α t ∈ C n → φ (α t) = β (n + n₀) t := fun n =>
    (hN' _ _ (hn₀ _ (Nat.le_add_left _ _))).1 0 (hcap n).2
  choose z' hz' f hfd hfb hfiff hfβ using hdata
  set C' : ℕ → Set ℂ := fun n => connectedComponentIn (D \ K' n) (z' n) with hC'def
  have hL1n : ∀ n, ∀ t ∈ T (η n), ‖β (n + n₀) t‖ < 1 → β (n + n₀) t ∉ K' n := fun n =>
    (hN' _ _ (hn₀ _ (Nat.le_add_left _ _))).2
  have hCo : ∀ n, IsOpen (C n) := fun n => (hDo.sdiff (hKc n)).connectedComponentIn
  have hC'o : ∀ n, IsOpen (C' n) := fun n => (hDo.sdiff (hK'c n)).connectedComponentIn
  have hCD : ∀ n, C n ⊆ D := fun n => (connectedComponentIn_subset _ _).trans sdiff_subset
  have hC'D : ∀ n, C' n ⊆ D := fun n => (connectedComponentIn_subset _ _).trans sdiff_subset
  have hCc : ∀ n, IsPreconnected (C n) := fun n => isPreconnected_connectedComponentIn
  -- the images of small disks in `C n`
  have hfopen : ∀ n, ∀ c ∈ C n, ∀ r > 0, f n '' (C n ∩ ball c r) ∈ 𝓝 (f n c) := by
    intro n c hc r hr
    have han : AnalyticAt ℂ (f n) c := (hfd n).analyticAt ((hCo n).mem_nhds hc)
    have hnb : C n ∩ ball c r ∈ 𝓝 c := inter_mem ((hCo n).mem_nhds hc) (ball_mem_nhds c hr)
    refine (han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hev' => ?_) (image_mem_map hnb)
    have h1 : ∀ᶠ y in 𝓝[≠] c, f n y = f n c ∧ y ∈ C n :=
      (hev'.and ((hCo n).mem_nhds hc)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, ⟨hy, hyC⟩, hy0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hy0 ((hfb n).injOn hyC hc hy)
  have hpre : ∀ z : ℂ, z ∈ D → ∃ t ∈ Icc 0 ζ, α t = z := fun z hz => by
    have : z ∈ α '' Icc 0 ζ := hαs ▸ ball_subset_closedBall hz
    exact this
  have hfD : ∀ n, MapsTo (f n) (C n) D := fun n z hz => hC'D n ((hfb n).mapsTo hz)
  -- no constant limit
  have hnc : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ w : ℂ,
      ¬ TendstoLocallyUniformlyOn (fun k => f (ψ k)) (fun _ => w) atTop D := by
    intro ψ hψ w hlim
    obtain ⟨r, hr1, hr⟩ : ∃ r < 1, ENNReal.ofReal (ζ / 2) ≤ volume {t ∈ Icc 0 ζ | ‖α t‖ ≤ r} := by
      set S : ℕ → Set ℝ := fun m => {t ∈ Icc 0 ζ | ‖α t‖ ≤ 1 - 1 / ((m : ℝ) + 2)} with hSdef
      have hSm : Monotone S := fun a b hab t ht => by
        refine ⟨ht.1, ht.2.trans ?_⟩
        have : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
        linarith
      have hU : (⋃ m, S m) = {t ∈ Icc 0 ζ | ‖α t‖ < 1} := by
        ext t
        simp only [mem_iUnion, hSdef, mem_ofPred_eq]
        constructor
        · rintro ⟨m, ht, h⟩
          exact ⟨ht, h.trans_lt (by
            have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            linarith)⟩
        · rintro ⟨ht, h⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          refine ⟨m, ht, ?_⟩
          have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
      have hvol : volume {t ∈ Icc 0 ζ | ‖α t‖ < 1} = ENNReal.ofReal ζ := by
        refine le_antisymm ((measure_mono fun t ht => ht.1).trans_eq (by rw [Real.volume_Icc, sub_zero])) ?_
        have h1 : Icc 0 ζ ⊆ {t ∈ Icc 0 ζ | ‖α t‖ < 1} ∪ {t ∈ Icc 0 ζ | ‖α t‖ = 1} := fun t ht => by
          rcases (hα_le t ht).lt_or_eq with h | h
          exacts [Or.inl ⟨ht, h⟩, Or.inr ⟨ht, h⟩]
        have h2 := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
        rwa [hα1, add_zero, Real.volume_Icc, sub_zero] at h2
      have htend := tendsto_measure_iUnion_atTop (μ := volume) hSm
      rw [hU, hvol] at htend
      have h3 : ENNReal.ofReal (ζ / 2) < ENNReal.ofReal ζ :=
        (ENNReal.ofReal_lt_ofReal_iff hζ).2 (half_lt_self hζ)
      obtain ⟨m, hm⟩ := (htend.eventually_const_lt h3).exists
      refine ⟨1 - 1 / ((m : ℝ) + 2), ?_, hm.le⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    set A : Set ℝ := {t ∈ Icc 0 ζ | ‖α t‖ ≤ r} with hA
    have hAm : MeasurableSet A := by
      have e : A = Icc 0 ζ ∩ α ⁻¹' closedBall 0 r := by
        ext t; simp [hA]
      rw [e]
      exact (hαc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall).measurableSet
    have hAI : A ⊆ Icc 0 ζ := fun t ht => ht.1
    -- the mass of a small disk at `w`
    have hmass : ∀ δ > 0, ∀ g : ℂ → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z ∈ closedBall w δ, g z = 1) →
        ζ / 2 ≤ ∫ z, g z ∂μ := by
      intro δ hδ g hg hg0 hg1
      have hlimK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 hlim (closedBall 0 r)
        (closedBall_subset_ball hr1) (isCompact_closedBall _ _)
      have hm : Tendsto (fun k => ψ k + n₀) atTop atTop :=
        (tendsto_add_atTop_nat n₀).comp hψ.tendsto_atTop
      have hlow : Tendsto (fun k => ζ / 2 - (σ (ψ k + n₀) + (ζ - τ (ψ k + n₀)))) atTop (𝓝 (ζ / 2)) := by
        have h1 := (tendsto_const_nhds (x := ζ / 2)).sub
          ((hσ.comp hm).add ((tendsto_const_nhds (x := ζ)).sub (hτ.comp hm)))
        simpa using h1
      refine le_of_tendsto_of_tendsto hlow ((hM g hg).comp hm) ?_
      have hsmall : ∀ᶠ k in atTop, η (ψ k) < 1 - r :=
        (hη0.comp hψ.tendsto_atTop).eventually_lt_const (by linarith)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlimK δ hδ, hsmall] with k hk hkη
      set n := ψ k with hn
      have hστn := hστ (n + n₀)
      have hgβ : ContinuousOn (fun t => g (β (n + n₀) t)) (Icc (σ (n + n₀)) (τ (n + n₀))) :=
        hg.comp_continuousOn ((hβc _).mono (hsub _))
      have hAC : ∀ t ∈ A, g (β (n + n₀) t) = 1 := by
        intro t ht
        have htK : α t ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 ht.2
        have htC : α t ∈ C n := by
          refine (hcap n).1 ⟨closedBall_subset_ball hr1 htK, fun h => ?_⟩
          rw [mem_closedBall, dist_comm, dist_eq_norm] at h
          have h1 := norm_sub_norm_le ρ (α t)
          linarith [ht.2]
        rw [← hfβ n t ht.1 htC]
        have h1 := hk (α t) htK
        rw [dist_comm] at h1
        exact hg1 _ (mem_closedBall.2 h1.le)
      change ζ / 2 - (σ (n + n₀) + (ζ - τ (n + n₀))) ≤ ∫ t in σ (n + n₀)..τ (n + n₀), g (β (n + n₀) t)
      rw [intervalIntegral.integral_of_le hστn.2.1.le, ← integral_Icc_eq_integral_Ioc]
      have h1 : volume.real (A ∩ Icc (σ (n + n₀)) (τ (n + n₀))) ≤ ∫ t in Icc (σ (n + n₀)) (τ (n + n₀)), g (β (n + n₀) t) := by
        have hi : IntegrableOn (fun t => g (β (n + n₀) t)) (Icc (σ (n + n₀)) (τ (n + n₀))) :=
          hgβ.integrableOn_Icc
        have h2 : ∫ t in Icc (σ (n + n₀)) (τ (n + n₀)), A.indicator (fun _ => (1 : ℝ)) t
            = volume.real (A ∩ Icc (σ (n + n₀)) (τ (n + n₀))) := by
          rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
        rw [← h2]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hAm) hi fun t => ?_
        by_cases ht : t ∈ A
        · rw [indicator_of_mem ht, hAC t ht]
        · rw [indicator_of_notMem ht]; exact hg0 _
      refine le_trans ?_ h1
      have h3 : A ⊆ (A ∩ Icc (σ (n + n₀)) (τ (n + n₀))) ∪ (Ico 0 (σ (n + n₀)) ∪ Ioc (τ (n + n₀)) ζ) := by
        intro t ht
        rcases lt_or_ge t (σ (n + n₀)) with h | h
        · exact Or.inr (Or.inl ⟨(hAI ht).1, h⟩)
        rcases lt_or_ge (τ (n + n₀)) t with h' | h'
        · exact Or.inr (Or.inr ⟨h', (hAI ht).2⟩)
        exact Or.inl ⟨ht, h, h'⟩
      have hfin : volume (A ∩ Icc (σ (n + n₀)) (τ (n + n₀))) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
      have h4 : ζ / 2 ≤ volume.real (A ∩ Icc (σ (n + n₀)) (τ (n + n₀))) + (σ (n + n₀) + (ζ - τ (n + n₀))) := by
        have h5 : ENNReal.ofReal (ζ / 2) ≤ volume (A ∩ Icc (σ (n + n₀)) (τ (n + n₀)))
            + (ENNReal.ofReal (σ (n + n₀)) + ENNReal.ofReal (ζ - τ (n + n₀))) := by
          refine hr.trans ((measure_mono h3).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_)))
          refine (measure_union_le _ _).trans_eq ?_
          rw [Real.volume_Ico, Real.volume_Ioc, sub_zero]
        have hb : 0 ≤ ζ - τ (n + n₀) := sub_nonneg.2 hστn.2.2
        rw [← ENNReal.ofReal_add hστn.1 hb, ← ENNReal.ofReal_toReal hfin,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg hστn.1 hb),
          ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (add_nonneg hστn.1 hb))] at h5
        exact h5
      linarith
    set g : ℕ → ℂ → ℝ := fun m z => max 0 (min 1 (2 - ((m : ℝ) + 1) * dist z w)) with hgdef
    have hgc : ∀ m, Continuous (g m) := fun m => by
      simp only [hgdef]; fun_prop
    have hg0 : ∀ m z, 0 ≤ g m z := fun m z => le_max_left _ _
    have hg1 : ∀ m z, g m z ≤ 1 := fun m z => max_le zero_le_one (min_le_left _ _)
    have hbig : ∀ m, ζ / 2 ≤ ∫ z, g m z ∂μ := by
      intro m
      have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine hmass (1 / ((m : ℝ) + 1)) (by positivity) (g m) (hgc m) (hg0 m) fun z hz => ?_
      rw [mem_closedBall, le_div_iff₀ hm0] at hz
      have h1 : (1 : ℝ) ≤ 2 - ((m : ℝ) + 1) * dist z w := by linarith
      simp only [hgdef, min_eq_left h1]
      exact max_eq_right zero_le_one
    have hdct : Tendsto (fun m => ∫ z, g m z ∂μ) atTop (𝓝 (∫ z, ({w} : Set ℂ).indicator (fun _ => (1 : ℝ)) z ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => (hgc m).aestronglyMeasurable)
        (integrable_const _) (fun m => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_of_nonneg (hg0 m z)]; exact hg1 m z
      by_cases hz : z = w
      · rw [indicator_of_mem (mem_singleton_iff.2 hz)]
        refine tendsto_const_nhds.congr fun m => ?_
        simp [hgdef, hz]
      · rw [indicator_of_notMem (by simpa using hz)]
        refine tendsto_const_nhds.congr' ?_
        have hd : 0 < dist z w := dist_pos.2 hz
        have h1 : ∀ᶠ m : ℕ in atTop, 2 / dist z w ≤ (m : ℝ) + 1 :=
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop _
        filter_upwards [h1] with m hm
        rw [div_le_iff₀ hd] at hm
        have h2 : min 1 (2 - ((m : ℝ) + 1) * dist z w) ≤ 0 := (min_le_right _ _).trans (by linarith)
        exact (max_eq_left h2).symm
    rw [integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one,
      show μ.real {w} = 0 by rw [measureReal_def, hμ, ENNReal.toReal_zero]] at hdct
    have := ge_of_tendsto' hdct hbig
    linarith
  -- at the circle
  have hbdry : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∀ n, η n < ‖x - ρ‖ / 2 →
      ∃ y : ℂ, ‖y‖ = 1 ∧ Tendsto (f n) (𝓝[C n] x) (𝓝 y) := by
    intro x hx hxρ n hn
    have hδ : 0 < ‖x - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxρ)
    have hrC : ∀ r ≤ ‖x - ρ‖ / 2, D ∩ ball x r ⊆ C n := by
      intro r hr z hz
      refine (hcap n).1 ⟨hz.1, fun h => ?_⟩
      rw [mem_closedBall] at h
      have h1 : dist z x < r := hz.2
      have h2 := dist_triangle x z ρ
      rw [dist_comm x z, dist_eq_norm x ρ] at h2
      linarith
    have hxD : x ∈ closure D := by
      rw [hD, closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 hx.le
    have hfilt : 𝓝[C n] x = 𝓝[D] x := by
      refine le_antisymm (nhdsWithin_mono _ (hCD n)) (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds x (half_pos hδ)))) (hrC _ le_rfl)
    have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxD
    -- cluster values
    have hseq : ∀ z : ℕ → ℂ, (∀ k, z k ∈ C n) → Tendsto z atTop (𝓝 x) →
        ∃ t ∈ Icc 0 ζ, α t = x ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k => f n (z (φ k))) atTop (𝓝 (β (n + n₀) t)) := by
      intro z hz hzx
      choose t ht htz using fun k => hpre _ (hCD n (hz k))
      obtain ⟨a, ha, φ, hφ, hta⟩ := isCompact_Icc.tendsto_subseq ht
      have htaw : Tendsto (fun k => t (φ k)) atTop (𝓝[Icc 0 ζ] a) :=
        tendsto_nhdsWithin_iff.2 ⟨hta, Eventually.of_forall fun k => ht _⟩
      have hαa : α a = x := by
        refine tendsto_nhds_unique ((hαc a ha).tendsto.comp htaw) ?_
        exact (hzx.comp hφ.tendsto_atTop).congr fun k => (htz (φ k)).symm
      refine ⟨a, ha, hαa, φ, hφ, ((hβc _ a ha).tendsto.comp htaw).congr fun k => ?_⟩
      change β (n + n₀) (t (φ k)) = f n (z (φ k))
      rw [← hfβ n _ (ht _) (by rw [htz]; exact hz _), htz]
    set P : Set ℂ := β (n + n₀) '' {t ∈ Icc 0 ζ | α t = x} with hP
    have hPf : P.Finite := (hN x hx hxρ).image _
    have hclus : ∀ e > 0, ∃ r > 0, ∀ z ∈ C n ∩ ball x r, ∃ p ∈ P, dist (f n z) p < e := by
      intro e he
      by_contra hcon
      push Not at hcon
      have h1 : ∀ k : ℕ, ∃ z ∈ C n ∩ ball x (1 / (k + 1)), ∀ p ∈ P, e ≤ dist (f n z) p := fun k =>
        hcon _ Nat.one_div_pos_of_nat
      choose z hz hzP using h1
      have hzx : Tendsto z atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun k => dist_nonneg) (fun k => (mem_ball.1 (hz k).2).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨a, ha, hαa, φ, hφ, hlim⟩ := hseq z (fun k => (hz k).1) hzx
      have hpP : β (n + n₀) a ∈ P := ⟨a, ⟨ha, hαa⟩, rfl⟩
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hlim e he).exists
      exact (not_lt.2 (hzP (φ k) _ hpP)) hk
    obtain ⟨y, hy⟩ : ∃ y, Tendsto (f n) (𝓝[D] x) (𝓝 y) := by
      have hsmall : ∀ r, min r (‖x - ρ‖ / 2) ≤ ‖x - ρ‖ / 2 := fun r => min_le_right _ _
      refine exists_tendsto_of_finite_cluster (D := D ∩ ball x (‖x - ρ‖ / 2)) (x := x) (f := f n) ?_ ?_ P hPf ?_
        |>.imp fun y hy => ?_
      · rw [inter_comm]
        exact isOpen_ball.inter_closure ⟨mem_ball_self (half_pos hδ), hxD⟩
      · intro r _
        have h1 : IsPreconnected (D ∩ ball x (‖x - ρ‖ / 2) ∩ ball x r) :=
          (((convex_ball _ _).inter (convex_ball _ _)).inter (convex_ball _ _)).isPreconnected
        exact h1.image _ ((hfd n).continuousOn.mono fun z hz => hrC _ le_rfl hz.1)
      · intro e he
        obtain ⟨r, hr, hrs⟩ := hclus e he
        exact ⟨r, hr, fun z hz => hrs z ⟨hrC _ le_rfl hz.1, hz.2⟩⟩
      · rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hδ)))] at hy
    rw [hfilt]
    refine ⟨y, ?_, hy⟩
    -- the modulus of the limit, by 24.L1
    have h1 : ∀ k : ℕ, ∃ z ∈ C n, dist z x < 1 / (k + 1) := by
      intro k
      have hx' : x ∈ closure (C n) := mem_closure_iff_nhdsWithin_neBot.2 (hfilt ▸ hne)
      exact Metric.mem_closure_iff.1 hx' _ Nat.one_div_pos_of_nat |>.imp fun z hz => ⟨hz.1, by rw [dist_comm]; exact hz.2⟩
    choose z hz hzd using h1
    have hzx : Tendsto z atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun k => dist_nonneg) (fun k => (hzd k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨a, ha, hαa, φ, hφ, hlim⟩ := hseq z hz hzx
    have hzD : Tendsto (fun k => z (φ k)) atTop (𝓝[D] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hzx.comp hφ.tendsto_atTop, Eventually.of_forall fun k => hCD n (hz _)⟩
    have hyβ : y = β (n + n₀) a := tendsto_nhds_unique (hy.comp hzD) hlim
    have haT : a ∈ T (η n) := by
      refine ⟨ha, by rw [hαa]; exact mem_closedBall_zero_iff.2 hx.le, fun h => ?_⟩
      rw [mem_ball, hαa, dist_eq_norm] at h
      change ‖x - ρ‖ < η n at h
      linarith
    rcases (hβ_le (n + n₀) a ha).lt_or_eq with hlt | heq1
    swap
    · rwa [hyβ]
    exfalso
    have hnK := hL1n n a haT hlt
    have hbD : β (n + n₀) a ∈ D \ K' n := ⟨mem_ball_zero_iff.2 hlt, hnK⟩
    have hbC' : β (n + n₀) a ∈ C' n := by
      refine mem_component_of_closure (hDo.sdiff (hK'c n)) hbD (mem_closure_of_tendsto hlim ?_)
      exact Eventually.of_forall fun k => (hfb n).mapsTo (hz _)
    obtain ⟨c, hc, hfc⟩ := (hfb n).surjOn hbC'
    have hzc : Tendsto (fun k => z (φ k)) atTop (𝓝 c) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      have h2 := hfopen n c hc r hr
      rw [hfc] at h2
      filter_upwards [hlim.eventually h2] with k hk
      obtain ⟨v, hv, hfv⟩ := hk
      rw [← (hfb n).injOn hv.1 (hz _) hfv]
      exact mem_ball.1 hv.2
    have hcx : x = c := tendsto_nhds_unique (hzx.comp hφ.tendsto_atTop) hzc
    have := mem_ball_zero_iff.1 (hCD n hc)
    rw [← hcx, hx] at this
    exact lt_irrefl _ this
  -- the maps continued to the circle
  set F : ℕ → ℂ → ℂ := fun n => extendFrom (C n) (f n) with hFdef
  have hFC : ∀ n, EqOn (F n) (f n) (C n) := fun n z hz =>
    extendFrom_eq (subset_closure hz) ((hfd n).continuousOn z hz)
  have hbig : ∀ δ > 0, ∀ᶠ n in atTop, η n < δ / 2 := fun δ hδ => hη0.eventually_lt_const (half_pos hδ)
  have hFbd : ∀ δ > 0, ∀ᶠ n in atTop, ContinuousOn (F n) (closedBall 0 1 \ ball ρ δ) ∧
      MapsTo (F n) (sphere 0 1 \ ball ρ δ) (sphere 0 1) := by
    intro δ hδ
    filter_upwards [hbig δ hδ] with n hn
    have hfar : ∀ x ∈ closedBall (0 : ℂ) 1 \ ball ρ δ, ‖x‖ = 1 → x ≠ ρ ∧ η n < ‖x - ρ‖ / 2 := by
      intro x hx _
      have h1 : δ ≤ ‖x - ρ‖ := by
        rw [← dist_eq_norm]; exact not_lt.1 hx.2
      refine ⟨fun h => ?_, by linarith⟩
      rw [h, sub_self, norm_zero] at h1
      linarith
    have hlim : ∀ x ∈ closedBall (0 : ℂ) 1 \ ball ρ δ, x ∈ closure (C n) ∧ ∃ y, Tendsto (f n) (𝓝[C n] x) (𝓝 y) := by
      intro x hx
      rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with h | h
      · have hxC : x ∈ C n := by
          refine (hcap n).1 ⟨mem_ball_zero_iff.2 h, fun h' => hx.2 ?_⟩
          rw [mem_closedBall] at h'
          exact mem_ball.2 (h'.trans_lt (by linarith))
        exact ⟨subset_closure hxC, _, (hfd n).continuousOn x hxC⟩
      · obtain ⟨hxρ, hxη⟩ := hfar x hx h
        obtain ⟨y, hy, hyt⟩ := hbdry x h hxρ n hxη
        refine ⟨?_, y, hyt⟩
        have hxD : x ∈ closure D := by
          rw [hD, closure_ball (0 : ℂ) one_ne_zero]
          exact mem_closedBall_zero_iff.2 h.le
        have h1 : x ∈ closure (D ∩ ball x (‖x - ρ‖ / 2)) := by
          rw [inter_comm]
          exact isOpen_ball.inter_closure ⟨mem_ball_self (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hxρ))), hxD⟩
        refine closure_mono (fun z hz => (hcap n).1 ⟨hz.1, fun h' => ?_⟩) h1
        rw [mem_closedBall] at h'
        have h2 := dist_triangle x z ρ
        rw [dist_comm x z, dist_eq_norm x ρ] at h2
        have h3 : dist z x < ‖x - ρ‖ / 2 := hz.2
        linarith
    refine ⟨continuousOn_extendFrom (fun x hx => (hlim x hx).1) fun x hx => (hlim x hx).2, fun x hx => ?_⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx.1
    have hxS : x ∈ closedBall (0 : ℂ) 1 \ ball ρ δ := ⟨sphere_subset_closedBall hx.1, hx.2⟩
    obtain ⟨hxρ, hxη⟩ := hfar x hxS hx1
    obtain ⟨y, hy, hyt⟩ := hbdry x hx1 hxρ n hxη
    have : (𝓝[C n] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hlim x hxS).1
    have e : F n x = y := extendFrom_eq (hlim x hxS).1 hyt
    rw [e, mem_sphere_zero_iff_norm]
    exact hy
  have hncF : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ w : ℂ,
      ¬ TendstoLocallyUniformlyOn (fun k => F (ψ k)) (fun _ => w) atTop D := by
    intro ψ hψ w h
    refine hnc ψ hψ w ((tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).2 fun L hL hLc => ?_)
    have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 h L hL hLc
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro d hd
    obtain ⟨r, hr1, hr⟩ : ∃ r < 1, L ⊆ closedBall (0 : ℂ) r := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, empty_subset _⟩
      obtain ⟨y, hy, hm⟩ := hLc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖y‖, mem_ball_zero_iff.1 (hL hy), fun z hz => mem_closedBall_zero_iff.2 (hm hz)⟩
    have h2 : ∀ᶠ k in atTop, η (ψ k) < 1 - r :=
      (hη0.comp hψ.tendsto_atTop).eventually_lt_const (by linarith)
    filter_upwards [h1 d hd, h2] with k hk hk2 z hz
    have hzC : z ∈ C (ψ k) := by
      refine (hcap _).1 ⟨hL hz, fun h' => ?_⟩
      rw [mem_closedBall, dist_comm, dist_eq_norm] at h'
      have h3 := norm_sub_norm_le ρ z
      have h4 := mem_closedBall_zero_iff.1 (hr hz)
      linarith
    rw [← hFC _ hzC]
    exact hk z hz
  obtain ⟨ψ, hψ, a, c, ha, hc, hunif, -⟩ := MoT.Pf.S24_L2.conformal_part ρ hρ C η hη0 hCo hCc hCD
    (fun n => (hcap n).1) F (fun n => (hfd n).congr (hFC n))
    (fun n => (hfb n).injOn.congr (hFC n).symm) (fun n z hz => by rw [hFC n hz]; exact hfD n hz) hncF hFbd
  change ∀ δ > 0, TendstoUniformlyOn (fun k => F (ψ k)) (mob a c) atTop (closedBall 0 1 \ ball ρ δ) at hunif
  set χ : ℕ → ℕ := fun k => ψ k + n₀ with hχdef
  have hχ : StrictMono χ := fun p q h => Nat.add_lt_add_right (hψ h) n₀
  -- `β` is `F ∘ α` away from `ρ`
  have hβF : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 ζ, α t ∈ closedBall 0 1 \ ball ρ δ →
      β (n + n₀) t = F n (α t) := by
    intro δ hδ
    filter_upwards [hbig (δ / 2) (half_pos hδ), hFbd (δ / 2) (half_pos hδ)] with n hn hFn t ht htα
    have hin : ∀ s ∈ Icc 0 ζ, ‖α s‖ < 1 → α s ∉ ball ρ (δ / 2) → β (n + n₀) s = F n (α s) := by
      intro s hs hs1 hsρ
      have hsC : α s ∈ C n := by
        refine (hcap n).1 ⟨mem_ball_zero_iff.2 hs1, fun h' => hsρ ?_⟩
        rw [mem_closedBall] at h'
        exact mem_ball.2 (h'.trans_lt (by linarith))
      rw [hFC n hsC, hfβ n s hs hsC]
    have htfar : δ ≤ dist (α t) ρ := not_lt.1 htα.2
    rcases (hα_le t ht).lt_or_eq with h1 | h1
    · exact hin t ht h1 fun h => by
        have := mem_ball.1 h
        linarith
    -- approximate `t` by times where `α` is inside
    have hcl : t ∈ closure {s ∈ Icc 0 ζ | ‖α s‖ < 1} := by
      rw [Metric.mem_closure_iff]
      intro d hd
      by_contra hcon
      push Not at hcon
      have h2 : Icc 0 ζ ∩ ball t d ⊆ {s ∈ Icc 0 ζ | ‖α s‖ = 1} := by
        rintro s ⟨hs, hsd⟩
        refine ⟨hs, (hα_le s hs).eq_of_not_lt fun h => ?_⟩
        have := hcon s ⟨hs, h⟩
        rw [dist_comm] at this
        exact (not_lt.2 this) (mem_ball.1 hsd)
      have h3 := measure_mono_null h2 hα1
      obtain ⟨p, q, hpq, hsubI⟩ : ∃ p q : ℝ, p < q ∧ Ioo p q ⊆ Icc 0 ζ ∩ ball t d := by
        refine ⟨max 0 (t - d), min ζ (t + d), ?_, fun s hs => ?_⟩
        · refine max_lt (lt_min hζ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
        · have h4 := max_lt_iff.1 hs.1
          have h5 := lt_min_iff.1 hs.2
          refine ⟨⟨h4.1.le, h5.1.le⟩, ?_⟩
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [h4.2], by linarith [h5.2]⟩
      have h6 := measure_mono_null hsubI h3
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h6
      linarith
    obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 hcl
    have hsw : Tendsto s atTop (𝓝[Icc 0 ζ] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hst, Eventually.of_forall fun k => (hs k).1⟩
    have hαs' : Tendsto (fun k => α (s k)) atTop (𝓝 (α t)) := (hαc t ht).tendsto.comp hsw
    have hev' : ∀ᶠ k in atTop, α (s k) ∉ ball ρ (δ / 2) := by
      filter_upwards [Metric.tendsto_nhds.1 hαs' (δ / 2) (half_pos hδ)] with k hk h
      have h1 := mem_ball.1 h
      have h2 := dist_triangle_left (α t) ρ (α (s k))
      linarith
    have hmem : α t ∈ closedBall (0 : ℂ) 1 \ ball ρ (δ / 2) :=
      ⟨htα.1, fun h => by
        have := mem_ball.1 h
        linarith⟩
    have h2 : Tendsto (fun k => α (s k)) atTop (𝓝[closedBall 0 1 \ ball ρ (δ / 2)] (α t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hαs', ?_⟩
      filter_upwards [hev'] with k hk
      exact ⟨mem_closedBall_zero_iff.2 (hs k).2.le, hk⟩
    have h3 : Tendsto (fun k => F n (α (s k))) atTop (𝓝 (F n (α t))) := (hFn.1 _ hmem).tendsto.comp h2
    have h4 : Tendsto (fun k => β (n + n₀) (s k)) atTop (𝓝 (β (n + n₀) t)) := (hβc _ t ht).tendsto.comp hsw
    refine tendsto_nhds_unique h4 (h3.congr' ?_)
    filter_upwards [hev'] with k hk
    exact (hin _ (hs k).1 (hs k).2 hk).symm
  have haway : ∀ δ > 0, ∀ e > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 ζ, α t ∈ closedBall 0 1 \ ball ρ δ →
      dist (mob a c (α t)) (β (χ k) t) < e := by
    intro δ hδ e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif δ hδ) e he,
      hψ.tendsto_atTop.eventually (hβF δ hδ)] with k h1 h2 t ht htα
    change dist (mob a c (α t)) (β (ψ k + n₀) t) < e
    rw [h2 t ht htα]
    exact h1 _ htα
  have hmobc : ContinuousOn (fun t => mob a c (α t)) (Icc 0 ζ) :=
    (continuousOn_mob ha).comp hαc fun t ht => mem_closedBall_zero_iff.2 (hα_le t ht)
  -- the images contain the disk near `mob x`
  have hcover : ∀ x : ℂ, ‖x‖ ≤ 1 → x ≠ ρ → ∃ r' > 0, ∀ᶠ k in atTop,
      D ∩ ball (mob a c x) r' ⊆ f (ψ k) '' (D ∩ ball x (‖x - ρ‖ / 2)) := by
    intro x hx hxρ
    have hδ : 0 < ‖x - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxρ)
    set r := ‖x - ρ‖ / 2 with hr
    have hr0 : 0 < r := half_pos hδ
    set m := (1 - ‖a‖ ^ 2) / 4 with hm
    have hm0 : 0 < m := by
      rw [hm]
      have : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
      linarith
    set r' := m * (r / 2) / 2 with hr'
    have hr'0 : 0 < r' := by positivity
    refine ⟨r', hr'0, ?_⟩
    have hxcl : x ∈ closure (D ∩ ball x r) := by
      rw [inter_comm]
      refine isOpen_ball.inter_closure ⟨mem_ball_self hr0, ?_⟩
      rw [hD, closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 hx
    have hmx : ContinuousWithinAt (mob a c) (D ∩ ball x r) x :=
      (continuousOn_mob ha x (mem_closedBall_zero_iff.2 hx)).mono (inter_subset_left.trans ball_subset_closedBall)
    obtain ⟨d, hd, hds⟩ := Metric.continuousWithinAt_iff.1 hmx (r' / 2) (half_pos hr'0)
    obtain ⟨z₁, hz₁, hz₁x⟩ := Metric.mem_closure_iff.1 hxcl (min d (r / 2)) (lt_min hd (half_pos hr0))
    have hz₁d : dist z₁ x < d := by rw [dist_comm]; exact hz₁x.trans_le (min_le_left _ _)
    have hz₁m := hds hz₁ hz₁d
    have hfar : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall x r, z ∈ closedBall (0 : ℂ) 1 \ ball ρ (r / 2) := by
      intro z hz
      refine ⟨hz.1, fun h => ?_⟩
      have h1 := mem_ball.1 h
      have h2 := mem_closedBall.1 hz.2
      have h3 := dist_triangle x z ρ
      rw [dist_comm x z, dist_eq_norm x ρ] at h3
      linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif (r / 2) (half_pos hr0)) (r' / 2) (half_pos hr'0),
      hψ.tendsto_atTop.eventually (hbig (r / 2) (half_pos hr0)),
      hψ.tendsto_atTop.eventually (hFbd (r / 2) (half_pos hr0))] with k hk1 hk2 hk3
    set n := ψ k with hn
    have hsubC : D ∩ ball x r ⊆ C n := by
      intro z hz
      refine (hcap n).1 ⟨hz.1, fun h => ?_⟩
      have h1 := (hfar z ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩).2
      rw [mem_closedBall] at h
      exact h1 (mem_ball.2 (h.trans_lt (by
        have : η n < r / 2 / 2 := hk2
        linarith)))
    set W := D ∩ ball (mob a c x) r' with hW
    have hWc : IsPreconnected W := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hopen : IsOpen (f n '' (D ∩ ball x r)) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 (hDo.inter isOpen_ball) z hz
      refine mem_of_superset (hfopen n z (hsubC hz) s hs) (image_mono fun y hy => hsb hy.2)
    have hne : (W ∩ f n '' (D ∩ ball x r)).Nonempty := by
      refine ⟨f n z₁, ⟨hfD n (hsubC hz₁), ?_⟩, mem_image_of_mem _ hz₁⟩
      have h1 := hk1 z₁ (hfar z₁ ⟨ball_subset_closedBall hz₁.1, ball_subset_closedBall hz₁.2⟩)
      rw [hFC n (hsubC hz₁), dist_comm] at h1
      have h2 := dist_triangle (f n z₁) (mob a c z₁) (mob a c x)
      exact mem_ball.2 (by linarith)
    refine hWc.subset_of_closure_inter_subset hopen hne ?_
    rintro y ⟨hycl, hyD, hyw⟩
    obtain ⟨v, hv, hvy⟩ := mem_closure_iff_seq_limit.1 hycl
    choose z hz hfz using hv
    obtain ⟨z₀, hz₀, φ, hφ, hzz⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter (isCompact_closedBall x r)).tendsto_subseq
      (fun i => ⟨ball_subset_closedBall (hz i).1, ball_subset_closedBall (hz i).2⟩)
    have hzw : Tendsto (fun i => z (φ i)) atTop (𝓝[closedBall 0 1 \ ball ρ (r / 2)] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hzz, Eventually.of_forall fun i =>
        hfar _ ⟨ball_subset_closedBall (hz _).1, ball_subset_closedBall (hz _).2⟩⟩
    have hFz : Tendsto (fun i => F n (z (φ i))) atTop (𝓝 (F n z₀)) :=
      (hk3.1 z₀ (hfar z₀ hz₀)).tendsto.comp hzw
    have hyF : y = F n z₀ := by
      refine tendsto_nhds_unique (hvy.comp hφ.tendsto_atTop) (hFz.congr fun i => ?_)
      change F n (z (φ i)) = v (φ i)
      rw [hFC n (hsubC (hz _)), hfz]
    have hz₀D : z₀ ∈ D := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀.1) fun h1 => ?_)
      have h2 := hk3.2 ⟨mem_sphere_zero_iff_norm.2 h1, (hfar z₀ hz₀).2⟩
      rw [← hyF, mem_sphere_zero_iff_norm] at h2
      exact (ne_of_lt (mem_ball_zero_iff.1 hyD)) h2
    have hz₀x : z₀ ∈ ball x r := by
      refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hz₀.2) fun h1 => ?_)
      have h2 := hk1 z₀ (hfar z₀ hz₀)
      rw [← hyF] at h2
      have h3 := dist_mob_ge (c := c) ha hc (mem_closedBall_zero_iff.1 hz₀.1) hx
      rw [h1, ← hm] at h3
      have h4 := dist_triangle (mob a c z₀) y (mob a c x)
      have h5 := mem_ball.1 hyw
      have h6 : m * r = 4 * r' := by rw [hr']; ring
      linarith
    refine ⟨z₀, ⟨hz₀D, hz₀x⟩, ?_⟩
    rw [hyF, hFC n (hsubC ⟨hz₀D, hz₀x⟩)]
  -- near `ρ`
  have hnear : ∀ e > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 ζ, dist (α t) ρ < δ →
      dist (β (χ k) t) (mob a c ρ) < e := by
    intro e he
    by_contra hcon
    push Not at hcon
    have hfreq : ∀ i : ℕ, ∃ᶠ k in atTop, ∃ t ∈ Icc 0 ζ, dist (α t) ρ < 1 / (i + 1) ∧
        e ≤ dist (β (χ k) t) (mob a c ρ) := fun i => hcon (1 / (i + 1)) Nat.one_div_pos_of_nat
    obtain ⟨p, hp, hpt⟩ := extraction_forall_of_frequently hfreq
    choose t ht htρ hte using hpt
    have hχp : Tendsto (fun i => χ (p i)) atTop atTop := (hχ.comp hp).tendsto_atTop
    -- times inside `[σ, τ]`
    set s : ℕ → ℝ := fun i => max (σ (χ (p i))) (min (t i) (τ (χ (p i)))) with hsdef
    have hsI : ∀ i, s i ∈ Icc (σ (χ (p i))) (τ (χ (p i))) := fun i =>
      ⟨le_max_left _ _, max_le (hστ _).2.1.le (min_le_right _ _)⟩
    have hsβ : ∀ i, β (χ (p i)) (s i) = β (χ (p i)) (t i) := by
      intro i
      have h1 := (hστ (χ (p i))).2.1.le
      rcases lt_or_ge (t i) (σ (χ (p i))) with h | h
      · rw [show s i = σ (χ (p i)) by
          simp only [hsdef]; exact max_eq_left ((min_le_left _ _).trans h.le)]
        exact (hβσ _ _ ⟨(ht i).1, h.le⟩).symm
      rcases lt_or_ge (τ (χ (p i))) (t i) with h' | h'
      · rw [show s i = τ (χ (p i)) by
          simp only [hsdef]; rw [min_eq_right h'.le]; exact max_eq_right h1]
        exact (hβτ _ _ ⟨h'.le, (ht i).2⟩).symm
      rw [show s i = t i by simp only [hsdef]; rw [min_eq_left h']; exact max_eq_right h]
    have hαt : Tendsto (fun i => α (t i)) atTop (𝓝 ρ) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun i => dist_nonneg) (fun i => (htρ i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hsI0 : ∀ i, s i ∈ Icc 0 ζ := fun i => hsub _ (hsI i)
    have hαsρ : Tendsto (fun i => α (s i)) atTop (𝓝 ρ) := by
      rw [Metric.tendsto_atTop]
      intro d hd
      obtain ⟨d1, hd1, h1⟩ := Metric.continuousWithinAt_iff.1 (hαc 0 h0mem) d hd
      obtain ⟨d2, hd2, h2⟩ := Metric.continuousWithinAt_iff.1 (hαc ζ hζmem) d hd
      have h3 : ∀ᶠ i in atTop, σ (χ (p i)) < d1 := (hσ.comp hχp).eventually_lt_const hd1
      have h4 : ∀ᶠ i in atTop, ζ - d2 < τ (χ (p i)) := (hτ.comp hχp).eventually_const_lt (by linarith)
      have h5 := Metric.tendsto_nhds.1 hαt d hd
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h3.and (h4.and h5))
      refine ⟨N1, fun i hi => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hN1 i hi
      have h6 := (hστ (χ (p i))).2.1.le
      rcases lt_or_ge (t i) (σ (χ (p i))) with h | h
      · have es : s i = σ (χ (p i)) := by
          simp only [hsdef]; exact max_eq_left ((min_le_left _ _).trans h.le)
        rw [es, ← hα0]
        refine h1 (es ▸ hsI0 i) ?_
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hστ _).1]
      rcases lt_or_ge (τ (χ (p i))) (t i) with h' | h'
      · have es : s i = τ (χ (p i)) := by
          simp only [hsdef]; rw [min_eq_right h'.le]; exact max_eq_right h6
        rw [es, ← hαζ]
        refine h2 (es ▸ hsI0 i) ?_
        rw [Real.dist_eq, abs_of_nonpos (by linarith [(hστ (χ (p i))).2.2])]
        linarith
      have es : s i = t i := by
        simp only [hsdef]; rw [min_eq_left h']; exact max_eq_right h
      rw [es]; exact a3
    -- times with value inside the disk
    have hstep' : ∀ i, ∃ v ∈ Icc (σ (χ (p i))) (τ (χ (p i))), ‖β (χ (p i)) v‖ < 1 ∧ |v - s i| < 1 / (i + 1) ∧
        dist (β (χ (p i)) v) (β (χ (p i)) (s i)) < 1 / (i + 1) := by
      intro i
      have h0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨d, hd, h1⟩ := Metric.continuousWithinAt_iff.1 (hβc _ (s i) (hsI0 i)) _ h0
      obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.1 (hM' _ (hsI i)) (min d (1 / ((i : ℝ) + 1))) (lt_min hd h0)
      rw [dist_comm] at hvd
      refine ⟨v, hv.1, hv.2, ?_, h1 (hsub _ hv.1) (hvd.trans_le (min_le_left _ _))⟩
      rw [← Real.dist_eq]; exact hvd.trans_le (min_le_right _ _)
    choose v hv hv1 hvs hvβ using hstep'
    have hvI : ∀ i, v i ∈ Icc 0 ζ := fun i => hsub _ (hv i)
    -- a limit of the values
    obtain ⟨w, hw, φ, hφ, hwl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      (x := fun i => β (χ (p i)) (s i)) fun i => mem_closedBall_zero_iff.2 (hβ_le _ _ (hsI0 i))
    have hone : Tendsto (fun i => (1 : ℝ) / ((φ i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hvw : Tendsto (fun i => β (χ (p (φ i))) (v (φ i))) atTop (𝓝 w) := by
      refine hwl.congr_dist ?_
      refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) hone
      rw [dist_comm]; exact (hvβ (φ i)).le
    have hwρ : w ≠ mob a c ρ := by
      intro h
      have h1 : ∀ i, e ≤ dist (β (χ (p (φ i))) (s (φ i))) (mob a c ρ) := fun i => by
        rw [hsβ]; exact hte (φ i)
      have h2 := ge_of_tendsto' (hwl.dist (tendsto_const_nhds (x := mob a c ρ))) h1
      rw [h, dist_self] at h2
      linarith
    obtain ⟨x, hx, hxw⟩ := mob_surj ha hc (mem_closedBall_zero_iff.1 hw)
    have hxρ : x ≠ ρ := fun h => hwρ (by rw [← hxw, h])
    have hδ : 0 < ‖x - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxρ)
    obtain ⟨r', hr', hcov⟩ := hcover x hx hxρ
    have hαv : Tendsto (fun i => α (v (φ i))) atTop (𝓝 ρ) := by
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hαc
      refine (hαsρ.comp hφ.tendsto_atTop).congr_dist ?_
      rw [Metric.tendsto_nhds]
      intro d hd
      obtain ⟨d1, hd1, h1⟩ := Metric.uniformContinuousOn_iff.1 huc d hd
      filter_upwards [hone.eventually_lt_const hd1] with i hi
      rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
      refine h1 _ (hsI0 _) _ (hvI _) ?_
      rw [dist_comm, Real.dist_eq]
      exact (hvs (φ i)).trans hi
    have hfin : ∀ᶠ i : ℕ in atTop, False := by
      have h1 := (hp.comp hφ).tendsto_atTop.eventually hcov
      have h2 := Metric.tendsto_nhds.1 hvw r' hr'
      have h3 := Metric.tendsto_nhds.1 hαv (‖x - ρ‖ / 2) (half_pos hδ)
      have h4 : ∀ᶠ i in atTop, η (ψ (p (φ i))) < ‖x - ρ‖ / 2 :=
        (hη0.comp (hψ.comp (hp.comp hφ)).tendsto_atTop).eventually_lt_const (half_pos hδ)
      filter_upwards [h1, h2, h3, h4] with i a1 a2 a3 a4
      set n := ψ (p (φ i)) with hn
      have hmem : β (n + n₀) (v (φ i)) ∈ D ∩ ball (mob a c x) r' := by
        rw [hxw]
        exact ⟨mem_ball_zero_iff.2 (hv1 (φ i)), mem_ball.2 a2⟩
      obtain ⟨z, hz, hfz⟩ := a1 hmem
      have hzC : z ∈ C n := by
        refine (hcap n).1 ⟨hz.1, fun h => ?_⟩
        rw [mem_closedBall] at h
        have h5 : dist z x < ‖x - ρ‖ / 2 := hz.2
        have h6 := dist_triangle x z ρ
        rw [dist_comm x z, dist_eq_norm x ρ] at h6
        linarith
      have hbC' : β (n + n₀) (v (φ i)) ∈ C' n := hfz ▸ (hfb n).mapsTo hzC
      have hαC : α (v (φ i)) ∈ C n := (hfiff n _ (hvI _)).2 hbC'
      have heq1 : α (v (φ i)) = z :=
        (hfb n).injOn hαC hzC (by rw [hfβ n _ (hvI _) hαC]; exact hfz.symm)
      have h5 : dist z x < ‖x - ρ‖ / 2 := hz.2
      rw [heq1] at a3
      have h6 := dist_triangle x z ρ
      rw [dist_comm x z, dist_eq_norm x ρ] at h6
      linarith
    exact hfin.exists.elim fun _ h => h
  -- the conclusion
  have hmobρ : ∀ e > 0, ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, dist z ρ < δ → dist (mob a c z) (mob a c ρ) < e :=
    fun e he => Metric.continuousWithinAt_iff.1
      (continuousOn_mob ha ρ (mem_closedBall_zero_iff.2 hρ.le)) e he
  have hmain : TendstoUniformlyOn (fun k => β (χ k)) (fun t => mob a c (α t)) atTop (Icc 0 ζ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    obtain ⟨δ1, hδ1, h1⟩ := hnear (e / 2) (half_pos he)
    obtain ⟨δ2, hδ2, h2⟩ := hmobρ (e / 2) (half_pos he)
    have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
    filter_upwards [h1, haway _ hδ e he] with k hk1 hk2 t ht
    by_cases h : dist (α t) ρ < min δ1 δ2
    · have a1 := hk1 t ht (h.trans_le (min_le_left _ _))
      have a2 := h2 (α t) (mem_closedBall_zero_iff.2 (hα_le t ht)) (h.trans_le (min_le_right _ _))
      have a3 := dist_triangle_right (mob a c (α t)) (β (χ k) t) (mob a c ρ)
      linarith
    · exact hk2 t ht ⟨mem_closedBall_zero_iff.2 (hα_le t ht), fun h' => h (mem_ball.1 h')⟩
  have hend : ∀ (s : ℕ → ℝ) (s₀ : ℝ), (∀ k, s k ∈ Icc 0 ζ) → s₀ ∈ Icc 0 ζ → Tendsto s atTop (𝓝 s₀) → α s₀ = ρ →
      Tendsto (fun k => β (χ k) (s k)) atTop (𝓝 (mob a c ρ)) := by
    intro s s₀ hs hs₀ hss hαs₀
    have hsw : Tendsto s atTop (𝓝[Icc 0 ζ] s₀) := tendsto_nhdsWithin_iff.2 ⟨hss, Eventually.of_forall hs⟩
    have h1 : Tendsto (fun k => mob a c (α (s k))) atTop (𝓝 (mob a c ρ)) := by
      rw [← hαs₀]
      exact (hmobc s₀ hs₀).tendsto.comp hsw
    refine h1.congr_dist ?_
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hmain e he] with k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
    exact hk _ (hs k)
  refine ⟨χ, hχ, a, c, ha, hc, hmain,
    hend _ 0 (fun k => hsub _ ⟨le_rfl, (hστ _).2.1.le⟩) h0mem (hσ.comp hχ.tendsto_atTop) hα0,
    hend _ ζ (fun k => hsub _ ⟨(hστ _).2.1.le, le_rfl⟩) hζmem (hτ.comp hχ.tendsto_atTop) hαζ, fun g hg => ?_⟩
  -- the limit of the occupation measures
  have h1 := (hM g hg).comp hχ.tendsto_atTop
  refine tendsto_nhds_unique h1 ?_
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have h2 : ∀ k, ∫ t in σ (χ k)..τ (χ k), g (β (χ k) t)
      = ∫ t in Icc 0 ζ, (Ioc (σ (χ k)) (τ (χ k))).indicator (fun t => g (β (χ k) t)) t := by
    intro k
    rw [intervalIntegral.integral_of_le (hστ _).2.1.le, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Icc_self.trans (hsub _))]
  have h3 : ∫ t in 0..ζ, g (mob a c (α t)) = ∫ t in Icc 0 ζ, g (mob a c (α t)) := by
    rw [intervalIntegral.integral_of_le hζ.le, integral_Icc_eq_integral_Ioc]
  rw [h3]
  refine Tendsto.congr (fun k => (h2 k).symm) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun k => ?_) (integrable_const _)
    (fun k => ?_) ?_
  · exact ((hg.comp_continuousOn (hβc _)).aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    refine (norm_indicator_le_norm_self _ _).trans (hB _ (mem_closedBall_zero_iff.2 (hβ_le _ _ ht)))
  · have h4 : ∀ᵐ t ∂volume.restrict (Icc 0 ζ), t ∈ Ioo 0 ζ := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := ζ))]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [h4] with t ht
    have h5 : ∀ᶠ k in atTop, t ∈ Ioc (σ (χ k)) (τ (χ k)) := by
      filter_upwards [(hσ.comp hχ.tendsto_atTop).eventually_lt_const ht.1,
        (hτ.comp hχ.tendsto_atTop).eventually_const_lt ht.2] with k a1 a2
      exact ⟨a1, a2.le⟩
    have h6 : Tendsto (fun k => g (β (χ k) t)) atTop (𝓝 (g (mob a c (α t)))) :=
      hg.continuousAt.tendsto.comp (hmain.tendsto_at (Ioo_subset_Icc_self ht))
    refine h6.congr' ?_
    filter_upwards [h5] with k hk
    exact (indicator_of_mem hk (fun t => g (β (χ k) t))).symm

end MoT.Pf.S24_L3
