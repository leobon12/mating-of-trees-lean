import MoT.Pf.S18_N5d
import IGBlueprint.Lib.N34_4EveryMeeting
import IGBlueprint.Lib.N29_11FinContact

/-!
# 18.N18.5: every contact of two flow lines of one plane field has no length

`S18_N5d` treats the fresh contacts of two lines. Every time of a flow line has a neighbourhood on which the line follows,
at fresh times, a flow line of the same angle from a nearby point (28.2), and the dense points near a seed are countably many.
So the clause holds at all contacts at which the two lines do not share an arc, in either direction. The two angles are those
of the two colours. For them the rule of a contact allows no crossing, so that no contact is left out.

The statement is in positions: `x` and `y` are the two lines, `Co x y r q` says that they go on together from the times `r`
and `q`, and `Co (neg x) (neg y) (-r) (-q)` that they arrived together. The chart of the half plane is any conformal map which
runs along `x` on the times `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

namespace MoT.Pf.S18_N5

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The angle of a flow line which carries a walk. -/
def WalkAngle (θ : ℝ) : Prop := θ = π / 2 ∨ θ = -π / 2

/-- **The rule of a contact of two walk lines, with no common arc.** The second line stays on one side, and the two do not go
on together from any nearby pair of times. -/
theorem side_of_rule (hk : flowing k) {θ φ s t : ℝ} (hθ : WalkAngle θ) (hφ : WalkAngle φ) {u v : ℂ} {γ δ : Ray}
    (hout : ¬ (Passage.fromRay ⊤ u γ (sd k) θ 0).sameOut (Passage.fromRay ⊤ v δ (sd k) φ 0) s t)
    (hr : (Passage.fromRay ⊤ u γ (sd k) θ 0).rule (Passage.fromRay ⊤ v δ (sd k) φ 0) k s t) :
    ∃ e, (Passage.fromRay ⊤ u γ (sd k) θ 0).onSide (Passage.fromRay ⊤ v δ (sd k) φ 0) s t e ∧
      (Passage.fromRay ⊤ u γ (sd k) θ 0).noCommonNear (Passage.fromRay ⊤ v δ (sd k) φ 0) s t := by
  obtain ⟨⟨e, d, hs⟩, hall, -⟩ := hr
  obtain ⟨hI, ⟨j, hj⟩, -, hz, hp⟩ := hall e d hs
  refine ⟨e, hp.1 (lt_of_le_of_ne ?_ fun h0 => ?_)⟩
  · -- the height difference of the two lines is a whole number of half periods
    have hχ := chi_pos' hk
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ - φ = n * π := by
      rcases hθ with rfl | rfl <;> rcases hφ with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩, ⟨0, by simp⟩]
    have hoff : (Passage.fromRay ⊤ v δ (sd k) φ 0).offset - (Passage.fromRay ⊤ u γ (sd k) θ 0).offset
        = (θ - φ) * chi k := by
      change (-φ * chi k - ((0 : ℤ) : ℝ) * (sd k).r) - (-θ * chi k - ((0 : ℤ) : ℝ) * (sd k).r) = _
      push_cast; ring
    have hd : d = ((n + 2 * j : ℤ) : ℝ) * (π * chi k) := by
      rw [hj, hoff, hn]; unfold period; push_cast; ring
    obtain ⟨m, hm⟩ : ∃ m : ℤ, e.sign * d = m * (π * chi k) := by
      cases e
      · exact ⟨-(n + 2 * j), by simp only [Side.sign]; rw [hd]; push_cast; ring⟩
      · exact ⟨n + 2 * j, by simp only [Side.sign]; rw [hd]; ring⟩
    rw [hm]
    have hπ : 0 < π * chi k := mul_pos Real.pi_pos hχ
    have h1 : -1 < (m : ℝ) := by
      have h2 := hI.1
      rw [hm] at h2
      nlinarith
    have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
    exact mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ m by omega)) hπ.le
  · obtain ⟨u', hu', v', hv', h1, h2, h3, -⟩ := hz.1 h0.symm
    exact hout ⟨u', hu', v', hv', h1, h2, h3⟩

/-- The points from which the helping lines start: the seed and a dense sequence about it. -/
def seedAt (z : ℂ) : Option ℕ → ℂ := fun i => i.elim z fun n => TopologicalSpace.denseSeq ℂ n + z

/-- **Every time of a line is followed, on a neighbourhood, by fresh times of a helping line** of the same angle. -/
theorem ae_helpers (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ (i : Option ℕ) (ε : ℝ) (σ : ℝ → ℝ), 0 < ε ∧
      ContinuousOn σ (Ioo (s - ε) (s + ε)) ∧ StrictMonoOn σ (Ioo (s - ε) (s + ε)) ∧
      ∀ r ∈ Ioo (s - ε) (s + ε), Fr (ln F θ (seedAt z i) h) (σ r) ∧
        Germ (ln F θ z h) (ln F θ (seedAt z i) h) r (σ r) := by
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have nice : ∀ᵐ h ∂plaw (sd k), ∀ i, Nice (ray F θ (seedAt z i) h) :=
    ae_all_iff.2 fun i => ae_ray hk hF θ (seedAt z i)
  have germ : ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i u, Fr (ln F θ (seedAt z i) h) u ∧
      Germ (ln F θ z h) (ln F θ (seedAt z i) h) s u := by
    rcases le_or_gt k (8/3) with hk' | hk'
    · filter_upwards [ae_injective hk hk' hF θ z, ae_ray hk hF θ z] with h h2 h4 s
      exact ⟨none, s, fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr he => hr.ne (h2 he),
        1, one_pos, id, rfl, continuousOn_id, strictMonoOn_id, fun r _ => rfl⟩
    · have hc : (sd k).ρ < avoid (sd k).q := by
        rw [rho_flow]
        show 2 - k < k / 2 - 2
        linarith
      have hG := (IGBlueprint.Lib.N28_4Fin.graph28_3 h27 h28 hk).1
      have hrep := (h28 (sd k) (good hk) hk.2 hc).1
      filter_upwards [ae_twin hk hG hF hrep θ (TopologicalSpace.denseRange_denseSeq ℂ) z] with h h2 s
      obtain ⟨i, u, hu, gu⟩ := h2 s
      exact ⟨some i, u, hu, gu⟩
  filter_upwards [nice, germ] with h ni ge s
  obtain ⟨i, u, hu, e, he, σ, rfl, hσ⟩ := ge s
  have R := (ni i).ridge (seedAt z i)
  obtain ⟨d, hd, -, hi⟩ := R.arc (σ s)
  have hfr : ∀ᶠ w in 𝓝 (σ s), Fr (ln F θ (seedAt z i) h) w :=
    IGBlueprint.Lib.N34_4.fresh_open R.cont ⟨d, hd, hi⟩ hu
  have hI : Ioo (s - e) (s + e) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt σ s := hσ.cont.continuousAt (mem_of_superset hI Ioo_subset_Icc_self)
  obtain ⟨a, b, hs, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hc hfr) hI)
  set ε := min (s - a) (b - s) with hε
  have hε0 : 0 < ε := lt_min (by linarith [hs.1]) (by linarith [hs.2])
  have hsub : Ioo (s - ε) (s + ε) ⊆ Ioo a b := Ioo_subset_Ioo
    (by linarith [min_le_left (s - a) (b - s)]) (by linarith [min_le_right (s - a) (b - s)])
  have hsub' : Ioo (s - ε) (s + ε) ⊆ Ioo (s - e) (s + e) := fun r hr => (hab (hsub hr)).2
  exact ⟨i, ε, σ, hε0, (hσ.cont.mono (hsub'.trans Ioo_subset_Icc_self)),
    hσ.mono.mono (hsub'.trans Ioo_subset_Icc_self),
    fun r hr => ⟨(hab (hsub hr)).1, germ_of_fol hσ (hsub' hr)⟩⟩

/-- The contacts of two lines at which they share no arc. -/
def Contact (x y : ℝ → ℂ) (r q : ℝ) : Prop :=
  x r = y q ∧ ¬ Co x y r q ∧ ¬ Co (neg x) (neg y) (-r) (-q)

/-- A contact of two lines is one of any two lines which follow them there. -/
theorem contact_germ {x y x' y' : ℝ → ℂ} {r q r' q' : ℝ} (gx : Germ x x' r r') (gy : Germ y y' q q')
    (h : Contact x y r q) : Contact x' y' r' q' := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by rw [gx.pos, gy.pos, h0], fun h => ?_, fun h => ?_⟩
  · exact h1 (gx.co.trans (h.trans gy.co.symm))
  · exact h2 (gx.co_neg.trans (h.trans gy.co_neg.symm))

/-- The fresh contacts of two helping lines which lie in one of countably many discs have no length. -/
private theorem ae_fresh_disc {γ : ℝ} (hR : GateNullChart γ) (hk : flowing (γ ^ 2))
    {F : WPField (sd (γ ^ 2)).r → PlaneRay} (hF : PlaneVersion (sd (γ ^ 2)) F) {θ φ : ℝ} (hθ : WalkAngle θ)
    (hφ : WalkAngle φ) (u v : ℂ) {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd (γ ^ 2)).r) (sd (γ ^ 2)) (plaw (sd (γ ^ 2))) u θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∃ j : ℤ, S h = ((ray F θ u h).addIndex j).sequence)
    (hT : RaySample (.plane (sd (γ ^ 2)).r) (sd (γ ^ 2)) (plaw (sd (γ ^ 2))) v φ id T)
    (hT' : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∃ j : ℤ, T h = ((ray F φ v h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ (m n : ℕ) (N M : ℤ),
      let c := TopologicalSpace.denseSeq ℂ m
      let ρ₀ : ℝ := 1 / ((n : ℝ) + 1)
      ∀ (R : Set ℝ), IsOpen R → ∀ (G : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
        DifferentiableOn ℂ G IGBlueprint.H → InjOn G IGBlueprint.H →
        ContinuousOn G (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
        IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ R → G x = ln F θ u h (ρ x)) →
        (∀ z ∈ IGBlueprint.H, ∀ r ∈ R, G z ≠ ln F θ u h r) →
        ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
        ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin G h') →
          qLenOn γ J (chg γ hWin G h') (J ∩ {x | ρ x ∈ R ∧ ∃ t,
            (Fr (ln F θ u h) (ρ x) ∧ Fr (ln F φ v h) t ∧ Contact (ln F θ u h) (ln F φ v h) (ρ x) t ∧
              ln F θ u h (ρ x) ∈ Metric.ball c ρ₀ ∧ u ∉ Metric.ball c ρ₀ ∧ v ∉ Metric.ball c ρ₀ ∧
              (discSheet u c N).marked ⊤ (S h) (ρ x) 0 ∧ (discSheet v c M).marked ⊤ (T h) t 0)}) = 0 := by
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have hprob := isProb_plaw (p := sd (γ ^ 2)) (good hk)
  have hid : HasLawOn (plaw (sd (γ ^ 2))) (id : PlaneField → PlaneField) (Background.plane (sd (γ ^ 2)).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  simp only [ae_all_iff]
  intro m n N M
  set c := TopologicalSpace.denseSeq ℂ m
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  by_cases hz : u ∉ Metric.ball c (1 / ((n : ℝ) + 1)) ∧ v ∉ Metric.ball c (1 / ((n : ℝ) + 1))
  swap
  · refine ae_of_all _ fun h R _ G J ρ _ _ _ _ _ _ _ _ J₀ _ _ => ae_of_all _ fun h' _ => ?_
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro x ⟨-, -, t, -, -, -, -, h1, h2, -⟩
    exact hz ⟨h1, h2⟩
  have ha : OnSheet (plaw (sd (γ ^ 2))) (γ ^ 2) (.plane (sd (γ ^ 2)).r) (sd (γ ^ 2)) θ id S
      (ballWin c (1 / ((n : ℝ) + 1))) (discSheet u c N) :=
    ⟨good hk, rfl, fits_plane hk, hid, hS, le_top, discSheet_over hρ hz.1 N⟩
  have hb : OnSheet (plaw (sd (γ ^ 2))) (γ ^ 2) (.plane (sd (γ ^ 2)).r) (sd (γ ^ 2)) φ id T
      (ballWin c (1 / ((n : ℝ) + 1))) (discSheet v c M) :=
    ⟨good hk, rfl, fits_plane hk, hid, hT, le_top, discSheet_over hρ hz.2 M⟩
  filter_upwards [null_fresh hR hk (plaw (sd (γ ^ 2))) (ballWin c (1 / ((n : ℝ) + 1))) (.plane (sd (γ ^ 2)).r)
      (.plane (sd (γ ^ 2)).r) (sd (γ ^ 2)) (sd (γ ^ 2)) (discSheet u c N) (discSheet v c M) θ φ id id S T ha hb,
    IGBlueprint.Lib.N29_11Fin.ae_fresh_local2 h27 hk hF θ φ hS hS' hT hT', hS', hT', ae_ray hk hF θ u,
    ae_ray hk hF φ v] with h hnull hrule ⟨i, hi⟩ ⟨j, hj⟩ hx hy
  intro R hRo G J ρ hGd hGi hGc hJ ρc ρi hval hoff J₀ hJ₀ hJJ
  have hfld : ∀ l : Sheet, l.field (ballWin c (1 / ((n : ℝ) + 1))) (sd (γ ^ 2)) (id h : PlaneField) =
      restrictField (ballWin c (1 / ((n : ℝ) + 1))) h := fun l => flow_field hk.1 l _ h
  have hpa : (Passage.fromRay ⊤ u (S h) (sd (γ ^ 2)) θ 0).pos = ln F θ u h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ v (T h) (sd (γ ^ 2)) φ 0).pos = ln F φ v h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  have key : ∀ e : Side, ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), _ := fun e =>
    hnull ((hfld _).trans (hfld _).symm) 0 0 e R hRo G J ρ hGd hGi hGc hJ ρc ρi
      (fun x hx hr => (hval x hx hr).trans (congrFun hpa _).symm)
      (fun z hz r hr => fun he => hoff z hz r hr (he.trans (congrFun hpa _))) J₀ hJ₀ hJJ
  filter_upwards [key .left, key .right] with h' hl hr he
  have hsub : ∀ e : Side, e = .left ∨ e = .right := fun e => by cases e <;> simp
  refine measure_mono_null ?_ (measure_union_null (hl he) (hr he))
  rintro x ⟨hxJ, hxR, t, hfa, hfb, ⟨h0, hco, hco'⟩, hmem, -, -, hmA, hmB⟩
  have hfx := hx.fine i u
  have hfy := hy.fine j v
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : ρ x ∈ N25_6Fin.Alive (around ⊤ u) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ v) (T h) := by rw [hj, hy.alive]; trivial
  set A := Passage.fromRay ⊤ u (S h) (sd (γ ^ 2)) θ 0 with hA
  set B := Passage.fromRay ⊤ v (T h) (sd (γ ^ 2)) φ 0 with hB
  have hfr : A.freshAt B (ρ x) t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hi]; exact hx.fresh_iff.2 hfa
    · rw [hB, hj]; exact hy.fresh_iff.2 hfb
    · rw [hpa, hpb]; exact h0
  have pa : IsPath A := hfx.isPath
  have pb : IsPath B := hfy.isPath
  have hout : ¬ A.sameOut B (ρ x) t := fun h1 =>
    hco (by rw [← hpa, ← hpb]; exact (IGBlueprint.Lib.N28_2Fin.sameOut_iff pa pb hsA htA).1 h1)
  have hin : ¬ A.sameIn B (ρ x) t := fun h1 =>
    hco' (by rw [← hpa, ← hpb]; exact (IGBlueprint.Lib.N28_2Fin.sameIn_iff pa pb hsA htA).1 h1)
  obtain ⟨O, H, hL⟩ := hrule _ _ hfr
  obtain ⟨e, hside, hnear⟩ := side_of_rule hk hθ hφ hout (hL.2.1 hin).2
  have hG : x ∈ J ∩ {x | ρ x ∈ R ∧ ∃ r, (A.freshAt B (ρ x) r ∧ A.pos (ρ x) ∈ points (ballWin c (1 / ((n : ℝ) + 1))) ∧
      (discSheet u c N).marked ⊤ (S h) (ρ x) 0 ∧ (discSheet v c M).marked ⊤ (T h) r 0 ∧ ¬ A.sameIn B (ρ x) r ∧
      A.onSide B (ρ x) r e ∧ A.noCommonNear B (ρ x) r) ∧ A.pos (ρ x) = B.pos r} := by
    refine ⟨hxJ, hxR, t, ⟨hfr, ?_, hmA, hmB, hin, hside, hnear⟩, hfr.2.2⟩
    rw [ballWin, IGBlueprint.Lib.N25_2.points_ballWin, hpa]
    exact hmem
  rcases hsub e with rfl | rfl
  exacts [Or.inl hG, Or.inr hG]

/-- **Every contact of two flow lines at which they share no arc has no length.** For almost every whole-plane field, in every
chart of the half plane which runs along the first line, the times of the chart at which the line has such a contact with the
second line have no length for almost every field of the cone. -/
theorem null_lines {γ : ℝ} (hR : GateNullChart γ) (hk : flowing (γ ^ 2))
    {F : WPField (sd (γ ^ 2)).r → PlaneRay} (hF : PlaneVersion (sd (γ ^ 2)) F) {θ φ : ℝ} (hθ : WalkAngle θ)
    (hφ : WalkAngle φ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ (R : Set ℝ), IsOpen R → ∀ (G : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
      DifferentiableOn ℂ G IGBlueprint.H → InjOn G IGBlueprint.H →
      ContinuousOn G (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
      IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ R → G x = ln F θ z h (ρ x)) →
      (∀ a ∈ IGBlueprint.H, ∀ r ∈ R, G a ≠ ln F θ z h r) →
      ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
      ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin G h') →
        qLenOn γ J (chg γ hWin G h')
          (J ∩ {x | ρ x ∈ R ∧ ∃ q, Contact (ln F θ z h) (ln F φ w h) (ρ x) q}) = 0 := by
  have hid : HasLawOn (plaw (sd (γ ^ 2))) (fun H : PlaneField => H) (plaw (sd (γ ^ 2))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  choose S _ hS _ using fun i => exists_ray_sample hk hF θ (seedAt z i)
  choose T _ hT _ using fun j => exists_ray_sample hk hF φ (seedAt w j)
  have hS' : ∀ i, ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence :=
    fun i => sample_ray hk hF (h := fun H => H) hid (hS i)
  have hT' : ∀ i, ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∃ j : ℤ, T i h = ((ray F φ (seedAt w i) h).addIndex j).sequence :=
    fun i => sample_ray hk hF (h := fun H => H) hid (hT i)
  have fresh := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_fresh_disc hR hk hF hθ hφ (seedAt z i) (seedAt w j) (hS i) (hS' i) (hT j) (hT' j)
  have nx : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i, Nice (ray F θ (seedAt z i) h) :=
    ae_all_iff.2 fun i => ae_ray hk hF θ (seedAt z i)
  have ny : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ j, Nice (ray F φ (seedAt w j) h) :=
    ae_all_iff.2 fun j => ae_ray hk hF φ (seedAt w j)
  have hS'' := ae_all_iff.2 hS'
  have hT'' := ae_all_iff.2 hT'
  filter_upwards [fresh, nx, ny, hS'', hT'', ae_helpers hk hF θ z, ae_helpers hk hF φ w]
    with h fresh nx ny eS eT gx gy
  intro R hRo G J ρ hGd hGi hGc hJ ρc ρi hval hoff J₀ hJ₀ hJJ
  choose i ε σ ε0 σc σm hσ using gx
  choose j δ τ δ0 τc τm hτ using gy
  obtain ⟨P, hP, hPU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s => Ioo (s - ε s) (s + ε s)) fun _ => isOpen_Ioo
  obtain ⟨Q, hQ, hQU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s => Ioo (s - δ s) (s + δ s)) fun _ => isOpen_Ioo
  have cover : ∀ (P : Set ℝ) (e : ℝ → ℝ), (∀ s, 0 < e s) →
      ⋃ s ∈ P, Ioo (s - e s) (s + e s) = ⋃ s, Ioo (s - e s) (s + e s) → ∀ r : ℝ, ∃ s ∈ P, r ∈ Ioo (s - e s) (s + e s) := by
    intro P e e0 h r
    have : r ∈ ⋃ s, Ioo (s - e s) (s + e s) :=
      mem_iUnion.2 ⟨r, by linarith [e0 r], by linarith [e0 r]⟩
    rw [← h] at this
    simpa only [mem_iUnion, exists_prop] using this
  -- the piece of the chart on which the first line follows the helping line of `s`
  let J' : ℝ → Set ℝ := fun s => J ∩ ρ ⁻¹' (R ∩ Ioo (s - ε s) (s + ε s))
  let R' : ℝ → Set ℝ := fun s => σ s '' (R ∩ Ioo (s - ε s) (s + ε s))
  have hJ' : ∀ s, IsOpen (J' s) := fun s => ρc.isOpen_inter_preimage hJ (hRo.inter isOpen_Ioo)
  have hR' : ∀ s, IsOpen (R' s) := fun s => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, b, hrab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hRo.inter isOpen_Ioo).mem_nhds hr)
    exact mem_of_superset (image_mem_nhds_of_strictMonoOn ((σm s).mono (hab.trans inter_subset_right))
      ((σc s).mono (hab.trans inter_subset_right)) hrab) (image_mono hab)
  have hpos : ∀ s, ∀ r ∈ Ioo (s - ε s) (s + ε s), ln F θ (seedAt z (i s)) h (σ s r) = ln F θ z h r :=
    fun s r hr => ((hσ s r hr).2).pos
  have main : ∀ s q : ℝ, ∀ m n : ℕ, ∀ N M : ℤ, ∀ᵐ h' ∂coneField γ (4 - γ ^ 2),
      MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin G h') → qLenOn γ (J' s) (chg γ hWin G h') (J' s ∩ {x | σ s (ρ x) ∈ R' s ∧ ∃ t,
        (Fr (ln F θ (seedAt z (i s)) h) (σ s (ρ x)) ∧ Fr (ln F φ (seedAt w (j q)) h) t ∧
          Contact (ln F θ (seedAt z (i s)) h) (ln F φ (seedAt w (j q)) h) (σ s (ρ x)) t ∧
          ln F θ (seedAt z (i s)) h (σ s (ρ x)) ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) ∧
          seedAt z (i s) ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) ∧
          seedAt w (j q) ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) ∧
          (discSheet (seedAt z (i s)) (TopologicalSpace.denseSeq ℂ m) N).marked ⊤ (S (i s) h) (σ s (ρ x)) 0 ∧
          (discSheet (seedAt w (j q)) (TopologicalSpace.denseSeq ℂ m) M).marked ⊤ (T (j q) h) t 0)}) = 0 := by
    intro s q m n N M
    have hsub : J' s ⊆ J := inter_subset_left
    refine fresh (i s) (j q) m n N M (R' s) (hR' s) G (J' s) (fun x => σ s (ρ x)) hGd hGi
      (hGc.mono (union_subset_union_right _ (image_mono hsub))) (hJ' s) ?_ ?_ ?_ ?_ J₀ hJ₀ (hsub.trans hJJ)
    · exact (σc s).comp (ρc.mono hsub) fun x hx => hx.2.2
    · intro x hx y hy h
      exact ρi hx.1 hy.1 ((σm s).injOn hx.2.2 hy.2.2 h)
    · intro x hx _
      rw [hpos s _ hx.2.2]
      exact hval x hx.1 hx.2.1
    · rintro a ha _ ⟨r, hr, rfl⟩
      rw [hpos s r hr.2]
      exact hoff a ha r hr.1
  have all : ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), ∀ s ∈ P, ∀ q ∈ Q, ∀ m n : ℕ, ∀ N M : ℤ, _ :=
    (ae_ball_iff hP).2 fun s _ => (ae_ball_iff hQ).2 fun q _ => ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
      ae_all_iff.2 fun N => ae_all_iff.2 fun M => main s q m n N M
  filter_upwards [all] with h' all he
  have small : ∀ s ∈ P, ∀ q ∈ Q, ∀ m n : ℕ, ∀ N M : ℤ, qLenOn γ J (chg γ hWin G h') _ = 0 :=
    fun s hs q hq m n N M => qLenOn_null_mono (hJ' s) inter_subset_left inter_subset_left (all s hs q hq m n N M he)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hP).2 fun s hs => (measure_biUnion_null_iff hQ).2 fun q hq =>
    measure_iUnion_null fun m => measure_iUnion_null fun n => measure_iUnion_null fun N =>
    measure_iUnion_null fun M => small s hs q hq m n N M)
  rintro x ⟨hxJ, hxR, t, ht⟩
  obtain ⟨s, hs, hxs⟩ := cover P ε ε0 hPU (ρ x)
  obtain ⟨q, hq, htq⟩ := cover Q δ δ0 hQU t
  obtain ⟨hfa, ga⟩ := hσ s _ hxs
  obtain ⟨hfb, gb⟩ := hτ q _ htq
  have hc := contact_germ ga gb ht
  -- a disc about the contact point which avoids the two seeds
  have na := nx (i s)
  have nb := ny (j q)
  set v := ln F θ (seedAt z (i s)) h (σ s (ρ x)) with hv
  have hvz : v ≠ seedAt z (i s) := na.ne_seed _
  have hvw : v ≠ seedAt w (j q) := by rw [hv, hc.1]; exact nb.ne_seed _
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v (seedAt z (i s))) (dist v (seedAt w (j q))) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨c, hcb, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvc : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hcb
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvc
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hza := hfar (seedAt z (i s)) (hn.trans_le (by linarith [min_le_left (dist v (seedAt z (i s))) (dist v (seedAt w (j q)))]))
  have hwb := hfar (seedAt w (j q)) (hn.trans_le (by linarith [min_le_right (dist v (seedAt z (i s))) (dist v (seedAt w (j q)))]))
  obtain ⟨a, ha⟩ := eS (i s)
  obtain ⟨b, hb⟩ := eT (j q)
  have hfx := na.fine a (seedAt z (i s))
  have hfy := nb.fine b (seedAt w (j q))
  rw [← ha] at hfx
  rw [← hb] at hfy
  have hsA : σ s (ρ x) ∈ N25_6Fin.Alive (around ⊤ (seedAt z (i s))) (S (i s) h) := by rw [ha, na.alive]; trivial
  have htA : τ q t ∈ N25_6Fin.Alive (around ⊤ (seedAt w (j q))) (T (j q) h) := by rw [hb, nb.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ (seedAt z (i s)) (S (i s) h) (sd (γ ^ 2)) θ 0).pos r =
      ln F θ (seedAt z (i s)) h r := fun r => by rw [ha]; exact na.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ (seedAt w (j q)) (T (j q) h) (sd (γ ^ 2)) φ 0).pos r =
      ln F φ (seedAt w (j q)) h r := fun r => by rw [hb]; exact nb.pos_eq r
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, IGBlueprint.Lib.N25_2.points_ballWin]; exact hvc
  obtain ⟨N, hN⟩ := exists_marked hρ hza hfx hsA
    (by rw [hfx.atPoint_eq (p := sd (γ ^ 2)) (θ := θ) (j := 0) hsA, hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by rw [hfy.atPoint_eq (p := sd (γ ^ 2)) (θ := φ) (j := 0) htA, hpb, ← hc.1, ← hv]; exact hmem) 0
  simp only [mem_iUnion, exists_prop]
  refine ⟨s, hs, q, hq, m, n, N, M, ⟨hxJ, hxR, hxs⟩, ⟨ρ x, ⟨hxR, hxs⟩, rfl⟩, τ q t, hfa, hfb, hc, hvc, hza, hwb,
    hN, hM⟩

end MoT.Pf.S18_N5
