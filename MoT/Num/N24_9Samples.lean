import MoT.Num.N24_9Disk

/-!
# 24.9: the arms of two samples

`feet_conn`: the real points which a chart sends to a cap are an interval. `rel`: two samples in two charts, with the same arms up to the exit from the cap `V`; the image between two
seeds is in `V` in the first sample. Then the arms of the two seeds are in the relation `Rel`, for each colour.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Ahead Loaded)
open IGBlueprint.Lib.N67_1Fin (Pic)
open IGBlueprint.Lib.N59_2 (mobiusSphere mobiusSphere_continuous)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

variable {Φ Φ' : SphereMap} {Ψ Ψ' : ℂ → ℂ} {β β' : ℂ → ℝ} {k k' : ℝ} {V : Set ℂ}

/-- **The feet in a cap** are an interval. -/
theorem feet_conn (hA : Vw Φ Ψ β k) (hV : RoundCap V) (hp : Φ pole ∉ pt '' V) : IsPreconnected {y : ℝ | Φ (realPt y) ∈ pt '' V} := by
  have hall : ∀ v ∈ V ∩ Metric.sphere 0 1, ∃ y : ℝ, Φ (realPt y) = pt v := by
    by_contra! hn
    obtain ⟨v, hv, hn⟩ := hn
    obtain ⟨q, hq, e⟩ : ∃ q ∈ closure half, Φ q = pt v := by
      have h1 : IsClosed (Φ '' closure half) := (half_compact.image_of_continuousOn hA.ext.2).isClosed
      have h2 : closure (onSphere dWin) ⊆ Φ '' closure half := closure_minimal (by rw [← hA.ext.1.2.2.1.image_eq]; exact image_mono subset_closure) h1
      refine h2 (image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, ?_, rfl⟩)
      rw [dpts, closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hv.2
    rcases N7_3Fin.closed_cases hq with h3 | h3 | ⟨y, h3⟩
    · obtain ⟨p, hp, e1⟩ := hA.ext.1.2.2.1.mapsTo h3
      rw [e] at e1
      rw [show p = v from OnePoint.coe_injective e1, dpts] at hp
      have h4 := mem_ball_zero_iff.1 hp
      rw [mem_sphere_zero_iff_norm.1 hv.2] at h4; exact lt_irrefl _ h4
    · rw [h3] at e; exact hp ⟨v, hv.1, e.symm⟩
    · exact hn y (h3 ▸ e)
  choose! Y hY using hall
  have hTi : {y : ℝ | Φ (realPt y) ∈ pt '' V} = Y '' (V ∩ Metric.sphere 0 1) := by
    ext y; constructor
    · rintro ⟨v, hv, e⟩
      have hv' : v ∈ V ∩ Metric.sphere 0 1 := ⟨hv, hA.rim e.symm⟩
      exact ⟨v, hv', N7_3Fin.realPt_inj (hA.inj (rc _) (rc _) ((hY v hv').trans e))⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv.1, (hY v hv).symm⟩
  rw [hTi]
  refine (arc_conn hV).image _ fun v hv => ?_
  have h1 : Tendsto (fun v' => realPt (Y v')) (𝓝[V ∩ Metric.sphere 0 1] v) (𝓝 (realPt (Y v))) := by
    refine pre_tendsto half_compact hA.ext.2 hA.inj (Eventually.of_forall fun _ => rc _) (rc _) ?_
    rw [hY v hv]
    refine ((OnePoint.continuous_coe.tendsto v).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v' hv' using (hY v' hv').symm
  have h2 : Tendsto (fun v' => ((Y v' : ℝ) : ℂ)) (𝓝[V ∩ Metric.sphere 0 1] v) (𝓝 ((Y v : ℝ) : ℂ)) := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h1
  exact (Complex.continuous_re.tendsto _).comp h2

variable {C C' : Set Sample} {K : ℝ} {u u' : ℕ → ℂ} {g g' : HField} {i j : ℕ} {s : Side}
  {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- The exit from a cap and the exit from its disk. -/
theorem through_ball {D : Curve} {c : ℂ} {r : ℝ} (hV : V = Metric.ball c r ∩ Metric.closedBall 0 1) (hD : D.trace ⊆ pt '' Metric.closedBall (0 : ℂ) 1) :
    D.through (pt '' V)ᶜ = D.through (pt '' Metric.ball c r)ᶜ := by
  have h : D.firstTime (pt '' V)ᶜ = D.firstTime (pt '' Metric.ball c r)ᶜ := by
    unfold Curve.firstTime
    congr 2; ext t
    refine and_congr_right fun ht => not_congr ⟨fun h => image_mono (hV ▸ inter_subset_left) h, fun h => ?_⟩
    obtain ⟨p, hp, e⟩ := h
    obtain ⟨q, hq, e'⟩ := hD (mem_image_of_mem _ ht)
    obtain rfl : p = q := OnePoint.coe_injective (e.trans e'.symm)
    exact ⟨p, hV ▸ ⟨hp, hq⟩, e⟩
  unfold Curve.through; rw [h]

/-- **The arms of one colour in the two samples.** -/
theorem rel {a b c d : ℝ} (hv : Vw Φ Ψ β k) (hv' : Vw Φ' Ψ' β' k') (hV : RoundCap V) (hp : Φ pole ∉ pt '' V) (hp' : Φ' pole ∉ pt '' V) (hdet : 0 < a * d - b * c)
    (hm : ∀ x ∈ closure half, Φ x = Φ' (mobiusSphere a b c d x)) (W : Whole C K u g) (W' : Whole C K u' g') (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R)
    (hJ : Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) ⊆ pt '' V)
    (hi : ((stoppedArm K .bare (u i) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' i) g' s).map Φ').through (pt '' V)ᶜ)
    (hj : ((stoppedArm K .bare (u j) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' j) g' s).map Φ').through (pt '' V)ᶜ) :
    Rel (mobiusSphere a b c d) (stoppedArm K .bare (u i) g s) (stoppedArm K .bare (u j) g s) (stoppedArm K .bare (u' i) g' s) (stoppedArm K .bare (u' j) g' s) := by
  obtain ⟨c₀, r₀, hr₀, eV⟩ := hV
  have hV : RoundCap V := ⟨c₀, r₀, hr₀, eV⟩
  set m := mobiusSphere a b c d with hmd
  set B : Set Sph := pt '' Metric.ball c₀ r₀ with hB
  have hBo : IsOpen B := sph_open Metric.isOpen_ball
  have hc := hv.ext.2; have hc' := hv'.ext.2
  have hcm := N59_2.mobiusSphere_bijOn_closure hdet
  have mc : Continuous m := mobiusSphere_continuous hdet
  have hVB : pt '' V ⊆ B := image_mono (eV ▸ inter_subset_left)
  have hBV : ∀ x ∈ closure half, Φ x ∈ B → Φ x ∈ pt '' V := fun x hx ⟨p, hp, e⟩ => by
    obtain ⟨q, hq, e'⟩ := hv.disk hx
    obtain rfl : p = q := OnePoint.coe_injective (e.trans e'.symm)
    exact ⟨p, eV ▸ ⟨hp, hq⟩, e⟩
  have hmp : ∀ x ∈ closure half, Φ x ∈ pt '' V → m x ≠ pole := fun x hx h e => hp' (by rw [← e, ← hm x hx]; exact h)
  have sA := W.smp.sub; have sA' := W'.smp.sub
  have tD : ∀ l, ((stoppedArm K .bare (u l) g s).map Φ).trace ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := fun l => by
    rw [N67_1Fin.trace_map' (hc.mono (sA l s))]; rintro _ ⟨x, hx, rfl⟩; exact hv.disk (sA l s hx)
  have tD' : ∀ l, ((stoppedArm K .bare (u' l) g' s).map Φ').trace ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := fun l => by
    rw [N67_1Fin.trace_map' (hc'.mono (sA' l s))]; rintro _ ⟨x, hx, rfl⟩; exact hv'.disk (sA' l s hx)
  rw [through_ball eV (tD i), through_ball eV (tD' i)] at hi
  rw [through_ball eV (tD j), through_ball eV (tD' j)] at hj
  -- the clocks of the arms in the charts
  have clk : ∀ l, 0 < N1_1.Lc ((stoppedArm K .bare (u l) g s).map Φ) ∧ 0 < N1_1.Lc (stoppedArm K .bare (u l) g s) := fun l => by
    obtain ⟨τ, S⟩ := W.stp l s
    obtain ⟨-, κ, D⟩ := W.dk hc hv.inj S
    have h1 := N67_1Fin.not_flat D.len le_rfl one_pos le_rfl
    rw [N60_4Fin.part_all] at h1
    unfold Curve.Nontrivial at h1
    rw [N67_1Fin.trace_map' (hc.mono (sA l s))] at h1
    exact ⟨D.len, N11_4Shb.lc_pos (nontrivial_of_image _ _ h1)⟩
  have clk' : ∀ l, 0 < N1_1.Lc ((stoppedArm K .bare (u' l) g' s).map Φ') := fun l => by
    obtain ⟨τ, S⟩ := W'.stp l s
    obtain ⟨-, κ, D⟩ := W'.dk hc' hv'.inj S
    exact D.len
  have picA : ∀ l, ∃ κ, Pic Φ (stoppedArm K .bare (u l) g s) κ := fun l =>
    let ⟨κ, h, _⟩ := pic_inj (clk l).2 (hc.mono (sA l s)) (hv.inj.mono (sA l s)); ⟨κ, h⟩
  have picA' : ∀ l, ∃ κ, Pic Φ' (stoppedArm K .bare (u' l) g' s) κ := fun l => by
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hne⟩ := N67_1Fin.not_flat (clk' l) le_rfl one_pos le_rfl
    have h1 : ∀ p ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1, Φ' ((stoppedArm K .bare (u' l) g' s).run q) = (((stoppedArm K .bare (u' l) g' s).map Φ').part 0 1).run p := fun p hp => by
      have : (((stoppedArm K .bare (u' l) g' s).map Φ').part 0 1).run p ∈ ((stoppedArm K .bare (u' l) g' s).map Φ').trace := by
        rw [N60_4Fin.part_all]; exact mem_image_of_mem _ hp
      rw [N67_1Fin.trace_map' (hc'.mono (sA' l s))] at this
      obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := this
      exact ⟨q, hq, e⟩
    obtain ⟨p', hp', e1⟩ := h1 p hp
    obtain ⟨q', hq', e2⟩ := h1 q hq
    exact N67_1Fin.exists_pic (hc'.mono (sA' l s)) hp' hq' (by rw [e1, e2]; exact hne)
  -- the change of the chart
  have mv : ∀ X : Curve, X.trace ⊆ closure half → X.map Φ = (X.map m).map Φ' := fun X hX => by
    rw [N67_1Fin.map_map' mc.continuousOn (hc'.mono fun _ ⟨x, hx, e⟩ => e ▸ hcm.mapsTo (hX hx))]
    exact N67_1Fin.map_congr' (hc.mono hX) fun x hx => hm x (hX hx)
  have mvs : ∀ X : Curve, X.trace ⊆ closure half → (X.map m).trace ⊆ closure half := fun X hX => by
    rw [N67_1Fin.trace_map' mc.continuousOn]; rintro _ ⟨x, hx, rfl⟩; exact hcm.mapsTo (hX hx)
  have st : ∀ l, (∃ t ∈ uIcc (tm K (u i) g) (tm K (u j) g), tm K (u l) g = t) → ((stoppedArm K .bare (u l) g s).map Φ).run 0 ∈ B := fun l ⟨t, ht, e⟩ => by
    obtain ⟨κ, P⟩ := picA l
    have h1 := P.run 0 ⟨le_rfl, zero_le_one⟩
    rw [P.zero, show (stoppedArm K .bare (u l) g s).run 0 = _ from W.smp.start l s] at h1
    rw [h1, ← W.smp.tm_run l]
    exact hVB (hJ (mem_image_of_mem _ ⟨_, e ▸ ht, rfl⟩))
  have cl : IsClosed (Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g))) := by
    refine ((isCompact_uIcc.image (N17_2Window.continuous_run _)).image_of_continuousOn (hc.mono ?_)).isClosed
    rw [← W.smp.shape.2.2.2.1]
    exact image_mono (uIcc_subset_Icc (Smp.tm_mem i) (Smp.tm_mem j))
  have T1 := W.disk_tails (i := i) (j := j) (s := s) hk hL hc hv.inj
  have T2 := W.disk_tails (i := j) (j := i) (s := s) hk hL hc hv.inj
  rw [uIcc_comm] at T2
  rcases exits (clk i).1 (clk j).1 hBo cl (hJ.trans hVB) (st i ⟨_, left_mem_uIcc, rfl⟩) (st j ⟨_, right_mem_uIcc, rfl⟩) T1 T2 with ⟨h1, h2⟩ | ⟨t, ht, t', ht', e, h1, h2⟩
  · -- both arms in the cap
    have whole : ∀ l, (∀ t ∈ Icc (0 : ℝ) 1, ((stoppedArm K .bare (u l) g s).map Φ).run t ∈ B) →
        ((stoppedArm K .bare (u l) g s).map Φ).through Bᶜ = ((stoppedArm K .bare (u' l) g' s).map Φ').through Bᶜ →
        stoppedArm K .bare (u' l) g' s = (stoppedArm K .bare (u l) g s).map m := fun l h e => by
      obtain ⟨r', -, e1, -, e2⟩ := same_prefix (clk l).1 hBo e ⟨zero_le_one, le_rfl⟩ h
      rw [e2 rfl, N60_4Fin.part_all, N60_4Fin.part_all, mv _ (sA l s)] at e1
      exact (cancel hc' hv'.inj (mvs _ (sA l s)) (sA' l s) e1).symm
    have inV : ∀ l, (∀ t ∈ Icc (0 : ℝ) 1, ((stoppedArm K .bare (u l) g s).map Φ).run t ∈ B) → ∀ x ∈ (stoppedArm K .bare (u l) g s).trace, Φ x ∈ pt '' V := fun l h x hx => by
      have h3 : Φ x ∈ ((stoppedArm K .bare (u l) g s).map Φ).trace := by rw [N67_1Fin.trace_map' (hc.mono (sA l s))]; exact mem_image_of_mem _ hx
      obtain ⟨t, ht, e⟩ := h3
      exact hBV x (sA l s hx) (e ▸ h t ht)
    obtain ⟨x, -, ex⟩ := N68_3Fin.arm_foot (W.smp.law i) s
    obtain ⟨y, -, ey⟩ := N68_3Fin.arm_foot (W.smp.law j) s
    have fin : ∀ X : Curve, X.finish ∈ X.trace := fun X => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine Or.inl ⟨whole i h1 hi, whole j h2 hj, ?_, {y : ℝ | Φ (realPt y) ∈ pt '' V}, feet_conn hv hV hp, fun x hx => hmp _ (rc x) hx, x, ?_, y, ?_, ex, ey⟩
    · rintro x (hx | hx)
      · exact hmp x (sA i s hx) (inV i h1 x hx)
      · exact hmp x (sA j s hx) (inV j h2 x hx)
    · show Φ (realPt x) ∈ pt '' V; rw [← ex]; exact inV i h1 _ (fin _)
    · show Φ (realPt y) ∈ pt '' V; rw [← ey]; exact inV j h2 _ (fin _)
  · -- common tails
    obtain ⟨r₁, hr₁, p1, q1, -⟩ := same_prefix (clk i).1 hBo hi ⟨ht.1.le, ht.2.le⟩ h1
    obtain ⟨r₂, hr₂, p2, q2, -⟩ := same_prefix (clk j).1 hBo hj ⟨ht'.1.le, ht'.2.le⟩ h2
    obtain ⟨l1, A1⟩ := q1 ht.2
    obtain ⟨l2, A2⟩ := q2 ht'.2
    have A3 : Ahead ((stoppedArm K .bare (u i) g s).map Φ) ((stoppedArm K .bare (u j) g s).map Φ) t t' := ⟨1, ⟨ht.2, le_rfl⟩, 1, ⟨ht'.2, le_rfl⟩, e⟩
    have flip : ∀ {A B : Curve} {t v : ℝ}, Ahead A B t v → Ahead B A v t := fun ⟨p, hp, q, hq, e⟩ => ⟨q, hq, p, hp, e.symm⟩
    have A4 := N67_1Fin.ahead_trans (clk j).1 ht'.1.le (N67_1Fin.ahead_trans (clk i).1 ht.1.le (flip A1) A3) A2
    have e' := W'.disk_coal hk hL hc' hv'.inj ⟨hr₁.1, l1⟩ ⟨hr₂.1, l2⟩ A4
    -- the times of the arms themselves
    have inv : ∀ {X : Curve} {F : SphereMap} {κ : ℝ → ℝ}, Pic F X κ → ∀ y ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, κ x = y := fun P y hy =>
      intermediate_value_Icc zero_le_one P.cts (by rwa [P.zero, P.one])
    obtain ⟨κ₁, P₁⟩ := picA i; obtain ⟨κ₂, P₂⟩ := picA j; obtain ⟨κ₃, P₃⟩ := picA' i; obtain ⟨κ₄, P₄⟩ := picA' j
    obtain ⟨t₁, ht₁, rfl⟩ := inv P₁ t (Ioo_subset_Icc_self ht)
    obtain ⟨t₂, ht₂, rfl⟩ := inv P₂ t' (Ioo_subset_Icc_self ht')
    obtain ⟨t₃, ht₃, rfl⟩ := inv P₃ r₁ hr₁
    obtain ⟨t₄, ht₄, rfl⟩ := inv P₄ r₂ hr₂
    have tl : ∀ {X : Curve} {F : SphereMap} {κ : ℝ → ℝ} (_ : Pic F X κ) {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1), (X.map F).part (κ t) 1 = (X.part t 1).map F := fun P _ ht => by
      have := P.part _ 1 ht.1 ht.2 le_rfl; rwa [P.one] at this
    have hd : ∀ {X : Curve} {F : SphereMap} {κ : ℝ → ℝ} (_ : Pic F X κ) {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1), (X.map F).part 0 (κ t) = (X.part 0 t).map F := fun P _ ht => by
      have := P.part 0 _ le_rfl ht.1 ht.2; rwa [P.zero] at this
    rw [tl P₁ ht₁, tl P₂ ht₂] at e
    rw [tl P₃ ht₃, tl P₄ ht₄] at e'
    rw [hd P₁ ht₁, hd P₃ ht₃] at p1
    rw [hd P₂ ht₂, hd P₄ ht₄] at p2
    have w1 := fun {l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => (N67_1Fin.part_sub (c := stoppedArm K .bare (u l) g s) ht.1 ht.2 le_rfl).trans (sA l s)
    have w2 := fun {l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => (N67_1Fin.part_sub (c := stoppedArm K .bare (u l) g s) le_rfl ht.1 ht.2).trans (sA l s)
    have w3 := fun {l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => (N67_1Fin.part_sub (c := stoppedArm K .bare (u' l) g' s) ht.1 ht.2 le_rfl).trans (sA' l s)
    have w4 := fun {l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => (N67_1Fin.part_sub (c := stoppedArm K .bare (u' l) g' s) le_rfl ht.1 ht.2).trans (sA' l s)
    have np : ∀ {l} {κ : ℝ → ℝ} (_ : Pic Φ (stoppedArm K .bare (u l) g s) κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
        (∀ r ∈ Icc 0 (κ t), ((stoppedArm K .bare (u l) g s).map Φ).run r ∈ B) → ∀ x ∈ ((stoppedArm K .bare (u l) g s).part 0 t).trace, m x ≠ pole := fun {l κ} P t ht h x hx => by
      refine hmp x (w2 ht hx) (hBV x (w2 ht hx) ?_)
      rw [N47_3Fin.trace_part _ le_rfl ht.1 ht.2] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
      rw [← P.run r hr1]
      exact h _ ⟨P.zero ▸ P.mono ⟨le_rfl, zero_le_one⟩ hr1 hr.1, P.mono hr1 ht hr.2⟩
    refine Or.inr ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, cancel hc hv.inj (w1 ht₁) (w1 ht₂) e, cancel hc' hv'.inj (w3 ht₃) (w3 ht₄) e', ?_, ?_, ?_⟩
    · rw [mv _ (w2 ht₁)] at p1; exact (cancel hc' hv'.inj (mvs _ (w2 ht₁)) (w4 ht₃) p1).symm
    · rw [mv _ (w2 ht₂)] at p2; exact (cancel hc' hv'.inj (mvs _ (w2 ht₂)) (w4 ht₄) p2).symm
    · rintro x (hx | hx)
      · exact np P₁ ht₁ h1 x hx
      · exact np P₂ ht₂ h2 x hx

end MoT.Num.N24_9
