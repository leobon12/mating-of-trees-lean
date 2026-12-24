import MoT.S33J1B

/-!
# Piece 29.N1, part D: one bead (deterministic)

`Pre`: the chord with its middle and the gluing of 27.3, without a time change. `bead_times`: in the bead `n` the contour runs during an open interval `I`
of contour times; there the chord is at the contour point at an increasing function of the contour time, which maps `I` onto the interval of capacity
times of the piece `n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-- Two parametrizations of one curve without constant intervals differ by an increasing homeomorphism. -/
theorem two_clocks {q₁ q₂ : ℝ → Sph} (h1 : ContinuousOn q₁ unitInterval) (h2 : ContinuousOn q₂ unitInterval)
    (n1 : ∀ x y : unitInterval, x < y → ¬ ∀ z ∈ Icc x y, q₁ z = q₁ x) (n2 : ∀ x y : unitInterval, x < y → ¬ ∀ z ∈ Icc x y, q₂ z = q₂ x)
    (e : Curve.ofFun q₁ = Curve.ofFun q₂) : ∃ ρ : unitInterval ≃o unitInterval, ∀ s : unitInterval, q₁ s = q₂ (ρ s) := by
  obtain ⟨φ₁, e1⟩ := N28_4.run_param_of_noPause h1 n1
  obtain ⟨φ₂, e2⟩ := N28_4.run_param_of_noPause h2 n2
  refine ⟨φ₁.symm.trans φ₂, fun s => ?_⟩
  have h3 := (e1 (φ₁.symm s)).symm.trans ((congrArg (fun c : Curve => c.run (φ₁.symm s)) e).trans (e2 (φ₁.symm s)))
  rw [φ₁.apply_symm_apply] at h3
  exact h3

theorem no_pause' {c : Curve} (h : c.start ≠ c.finish) (x y : unitInterval) (hxy : x < y) : ¬ ∀ z ∈ Icc x y, c.run z = c.run x := fun hc => by
  obtain ⟨u, h1, h2, h3⟩ := N38_1Fin.no_pause h hxy
  refine h3 ?_
  have := hc u ⟨h1, h2⟩
  rwa [N1_2.run_eq_rep c u, N1_2.run_eq_rep c x] at this

theorem run_ge {c : Curve} {t : ℝ} (h : 1 ≤ t) : c.run t = c.run 1 := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · rw [N1_1.run_one, Curve.run, dite_eq_right (fun h' => absurd h'.2 (not_le.2 h)), ite_eq_right (by linarith)]

variable {γ : ℝ} {x : HField × Curve} {d : CutData} {φ : Side → Pos → Pos}

/-- The chord, the list of its middle and the gluing of its two forests. -/
structure Pre (γ : ℝ) (x : HField × Curve) (d : CutData) (φ : Side → Pos → Pos) : Prop where
  drives : Drives (capOf x.2) x.2
  shape : WallShape x.2
  rough : NoSimplePiece x.2
  list : d.Of γ half midWalls (one x)
  out : forget (mid γ (one x)) = d.out
  weld : Welding γ (mid γ (one x)) (forestOf γ x) φ
  cross : ∀ n l g b, mid γ (one x) n = some (l, g, b) →
    IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = x.2.inBlock (d.piece n).U

/-- The coordinate of the contour in the bead `n`. -/
def yAt (γ : ℝ) (x : HField × Curve) (φ : Side → Pos → Pos) (n : ℕ) (v : ℝ≥0) : Sph := (φ .left (contourPt γ bare (forestOf γ x .left) v)).2.1 n

theorem Pre.piece (W : Pre γ x d φ) {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve} (hn : mid γ (one x) n = some (l, g, b)) :
    IsPiece half (wall x.2) (d.piece n) ∧ g = chg γ hWin (localCoord (d.piece n).F) x.1 := by
  have h1 : d.out n = some (l, g) := by rw [← W.out, forget, RawChain.map, hn]; rfl
  obtain ⟨l', h', c', h2, h3, h4⟩ := W.list.1 n l g h1
  obtain ⟨-, rfl, rfl⟩ := one_some h2
  exact ⟨h3, h4⟩

theorem Pre.ends (W : Pre γ x d φ) : x.2.start ≠ x.2.finish := by
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun (N4_3Start.fromTime_continuousOn W.drives.gen)
  have h1 : x.2.finish = pole := by
    have h2 : (capOf x.2).path.finish = (capOf x.2).fromTime 1 := by
      have h3 := hψ.run 1 ⟨zero_le_one, le_rfl⟩
      have h4 : ψ 1 = 1 := by
        obtain ⟨s, hs, e⟩ := hψ.surj (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
        have h5 := hψ.mono hs (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩) hs.2
        exact le_antisymm (hψ.maps ⟨zero_le_one, le_rfl⟩).2 (e ▸ h5)
      rwa [h4] at h3
    rw [W.drives.path] at h2
    rw [h2, N4_5I.fromTime_one W.drives.life]
  rw [Zip.start_eq W.drives, h1]
  exact OnePoint.coe_ne_infty _

/-- **One bead.** `I` is the open interval of contour times, `J` the open interval of capacity times, `f` the change of time. -/
structure BeadTimes (γ : ℝ) (x : HField × Curve) (φ : Side → Pos → Pos) (F : SphereMap) (n : ℕ) (I J : Set ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  ne : I.Nonempty
  op : IsOpen I
  conn : I.OrdConnected
  cont : Continuous (yAt γ x φ n)
  mono : StrictMonoOn f I
  img : f '' I = J
  val : ∀ v ∈ I, pt ((capOf x.2).η (f v)) = F (yAt γ x φ n v)
  mark : ∀ v ∈ I, ∀ w ∈ I, v < w → ∃ q ∈ Ioo v w, yAt γ x φ n q ≠ pt 0 ∧ yAt γ x φ n q ≠ pole
  off : ∀ v ∉ I, (yAt γ x φ n v = pt 0 ∧ ∀ i ∈ I, v < i) ∨ (yAt γ x φ n v = pole ∧ ∀ i ∈ I, i < v)

theorem bead_times (W : Pre γ x d φ) {T : ℝ → ℝ≥0} (T1 : StrictMonoOn T (Ico 0 1)) (T3 : ∀ r ∈ Ico (0 : ℝ) 1, x.2.run r = pt ((capOf x.2).η (T r)))
    {n : ℕ} (hn : (mid γ (one x) n).isSome) :
    ∃ I f, BeadTimes γ x φ (d.piece n).F n I (T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U)) f := by
  obtain ⟨⟨l, g, b⟩, hn⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨hp, -⟩ := W.piece hn
  obtain ⟨⟨b0, b1, b2⟩, hb⟩ := W.cross n l g b hn
  obtain ⟨θ, t1, t2, t3, ⟨vE, t4⟩, t5, t6⟩ := W.weld.chord n l g b hn
  have hi := S28C3.piece_inj W.shape hp
  have hF : ContinuousOn (d.piece n).F (closure half) := (hp.2 .left).1.1.2
  have hy : ∀ v, yAt γ x φ n v = (b 0).run (θ v) := t6
  have hbne : (b 0).start ≠ (b 0).finish := by rw [b0, b1]; exact (OnePoint.coe_ne_infty _)
  obtain ⟨hlt, -, -, -⟩ := W.shape.through _ hp
  set F := (d.piece n).F with hFd
  set σ := x.2.firstIn (d.piece n).U with hσ
  set τ := x.2.lastIn (d.piece n).U with hτ
  have hne : (x.2.inRegion (d.piece n).U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp only [hσ, hτ, Curve.firstIn, Curve.lastIn, h, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at hlt
  have hσ0 : 0 ≤ σ := le_csInf hne fun r hr => hr.1.1
  have hτ1 : τ ≤ 1 := csSup_le hne fun r hr => hr.1.2
  have hmem : ∀ s : unitInterval, (b 0).run s ∈ closure half := fun s => b2 ⟨s, s.2, rfl⟩
  -- the two parametrizations
  obtain ⟨ρ, hρ⟩ := two_clocks (q₁ := F ∘ (b 0).run) (q₂ := fun s => x.2.run (σ + (τ - σ) * s))
    (hF.comp (N17_2Window.continuous_run _).continuousOn fun s hs => hmem ⟨s, hs⟩)
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
    (fun s s' hss hc => no_pause' hbne s s' hss fun z hz => hi (hmem z) (hmem s) (hc z hz))
    (fun s s' hss hc => by
      have hin : ∀ s : unitInterval, σ + (τ - σ) * s ∈ unitInterval := fun s =>
        ⟨by nlinarith [s.2.1], by nlinarith [s.2.2, mul_le_of_le_one_right (sub_pos.2 hlt).le s.2.2]⟩
      refine no_pause' W.ends ⟨_, hin s⟩ ⟨_, hin s'⟩
        (show σ + (τ - σ) * (s : ℝ) < σ + (τ - σ) * s' by have : (s : ℝ) < s' := hss; nlinarith [sub_pos.2 hlt]) fun z hz => ?_
      have h1 : σ + (τ - σ) * (s : ℝ) ≤ z := hz.1
      have h2 : (z : ℝ) ≤ σ + (τ - σ) * s' := hz.2
      have hd := sub_pos.2 hlt
      have h3 : (s : ℝ) ≤ (z - σ) / (τ - σ) := by rw [le_div_iff₀ hd]; linarith
      have h4 : (z - σ) / (τ - σ) ≤ s' := by rw [div_le_iff₀ hd]; linarith
      have h5 := hc ⟨(z - σ) / (τ - σ), s.2.1.trans h3, h4.trans s'.2.2⟩ ⟨h3, h4⟩
      have h6 : σ + (τ - σ) * ((z - σ) / (τ - σ)) = z := by rw [mul_div_cancel₀ _ hd.ne']; ring
      simp only [h6] at h5
      exact h5)
    hb
  have h0 : ∀ v, 0 ≤ θ v := fun v => by rw [← t3]; exact t2 zero_le
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : ∀ {v}, θ v ∈ Ioo (0 : ℝ) 1 → ((P (θ v) : unitInterval) : ℝ) = θ v := fun h => by
    simp only [P, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h)]
  let u : ℝ≥0 → ℝ := fun v => σ + (τ - σ) * ρ (P (θ v))
  have hρ0 : ρ 0 = 0 := OrderIso.map_bot ρ
  have hρ1 : ρ 1 = 1 := OrderIso.map_top ρ
  have hd := sub_pos.2 hlt
  have hu : ∀ {v}, θ v ∈ Ioo (0 : ℝ) 1 → u v ∈ Ioo σ τ := fun {v} h => by
    have h1 : (0 : ℝ) < ρ (P (θ v)) := by
      have : ρ 0 < ρ (P (θ v)) := ρ.strictMono (show ((0 : unitInterval) : ℝ) < P (θ v) by rw [hP h]; exact h.1)
      rw [hρ0] at this; exact this
    have h2 : (ρ (P (θ v)) : ℝ) < 1 := by
      have : ρ (P (θ v)) < ρ 1 := ρ.strictMono (show (P (θ v) : ℝ) < ((1 : unitInterval) : ℝ) by rw [hP h]; exact h.2)
      rw [hρ1] at this; exact this
    constructor
    · show σ < σ + (τ - σ) * _; nlinarith
    · show σ + (τ - σ) * _ < τ; nlinarith
  have hIco : ∀ {r}, r ∈ Ioo σ τ → r ∈ Ico (0 : ℝ) 1 := fun h => ⟨hσ0.trans h.1.le, h.2.trans_le hτ1⟩
  have hsm : ∀ {v w}, θ v ∈ Ioo (0 : ℝ) 1 → θ w ∈ Ioo (0 : ℝ) 1 → v < w → u v < u w := fun {v w} hv hw h => by
    have h1 : P (θ v) < P (θ w) := show (P (θ v) : ℝ) < P (θ w) by rw [hP hv, hP hw]; exact t5 v w h hv.1 hv.2
    have h2 : (ρ (P (θ v)) : ℝ) < ρ (P (θ w)) := ρ.strictMono h1
    show σ + (τ - σ) * _ < σ + (τ - σ) * _; nlinarith
  have hsurj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ v, θ v = s := fun s hs => by
    obtain ⟨v, -, hv⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ vE) t1.continuousOn (by rw [t3, t4]; exact hs)
    exact ⟨v, hv⟩
  refine ⟨θ ⁻¹' Ioo 0 1, fun v => T (u v), ?_, isOpen_Ioo.preimage t1, ordConnected_Ioo.preimage_mono t2, ?_, fun v hv w hw h => ?_, ?_, fun v hv => ?_,
    fun v hv w hw h => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := hsurj (1 / 2) (by norm_num)
    exact ⟨v, by rw [mem_preimage, hv]; norm_num⟩
  · rw [show yAt γ x φ n = fun v => (b 0).run (θ v) from funext hy]
    exact (N17_2Window.continuous_run _).comp t1
  · exact T1 (hIco (hu hv)) (hIco (hu hw)) (hsm hv hw h)
  · refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hu hv, rfl⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    have h1 : (r - σ) / (τ - σ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hr.1]) hd, by rw [div_lt_one hd]; linarith [hr.2]⟩
    let m : unitInterval := ρ.symm ⟨_, Ioo_subset_Icc_self h1⟩
    have hm : ρ m = ⟨_, Ioo_subset_Icc_self h1⟩ := ρ.apply_symm_apply _
    obtain ⟨v, hv⟩ := hsurj m m.2
    have hmI : (m : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne m.2.1 fun e => ?_
        rw [show m = 0 from Subtype.ext e.symm, hρ0] at hm
        exact h1.1.ne (congrArg Subtype.val hm)
      · refine lt_of_le_of_ne m.2.2 fun e => ?_
        rw [show m = 1 from Subtype.ext e, hρ1] at hm
        exact h1.2.ne' (congrArg Subtype.val hm)
    refine ⟨v, by rw [mem_preimage, hv]; exact hmI, ?_⟩
    show T (σ + (τ - σ) * ρ (P (θ v))) = T r
    rw [show P (θ v) = m by simp only [P, hv, projIcc_val], hm]
    congr 1
    show σ + (τ - σ) * ((r - σ) / (τ - σ)) = r
    rw [mul_div_cancel₀ _ hd.ne']; ring
  · have h1 := hρ (P (θ v))
    rw [Function.comp_apply, hP hv, ← hy v] at h1
    rw [h1, T3 _ (hIco (hu hv))]
  · -- the chord of the bead does not pause
    have h1 := t5 v w h hv.1 hv.2
    obtain ⟨w', hw1, hw2⟩ := exists_between h
    obtain ⟨w'', hv1, hv2⟩ := exists_between hw1
    by_contra! hc
    have hm : ∀ q ∈ Ioo v w, θ q ∈ Ioo (0 : ℝ) 1 := fun q hq => ⟨hv.1.trans_le (t2 hq.1.le), (t2 hq.2.le).trans_lt hw.2⟩
    have hvw : θ w'' < θ w' := t5 _ _ hv2 (hm _ ⟨hv1, hv2.trans hw2⟩).1 (hm _ ⟨hv1, hv2.trans hw2⟩).2
    have hval : ∀ s ∈ Icc (θ w'') (θ w'), (b 0).run s = pt 0 ∨ (b 0).run s = pole := fun s hs => by
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hv2.le t1.continuousOn hs
      rw [← hy q]
      by_cases h0 : yAt γ x φ n q = pt 0
      · exact .inl h0
      · exact .inr (hc q ⟨hv1.trans_le hq.1, hq.2.trans_lt hw2⟩ h0)
    have hpre : IsPreconnected ((b 0).run '' Icc (θ w'') (θ w')) := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
    have hfin : ((b 0).run '' Icc (θ w'') (θ w')).Finite := (toFinite ({pt 0, pole} : Set Sph)).subset (by
      rintro _ ⟨s, hs, rfl⟩; exact hval s hs)
    have hsub : ((b 0).run '' Icc (θ w'') (θ w')).Subsingleton := by
      by_contra hc
      exact hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hc) hfin
    refine no_pause' hbne ⟨θ w'', Ioo_subset_Icc_self (hm _ ⟨hv1, hv2.trans hw2⟩)⟩ ⟨θ w', Ioo_subset_Icc_self (hm _ ⟨hv1.trans hv2, hw2⟩)⟩ hvw fun z hz =>
      hsub ⟨z, hz, rfl⟩ ⟨_, ⟨le_rfl, hvw.le⟩, rfl⟩
  · rcases (h0 v).eq_or_lt with h1 | h1
    · refine .inl ⟨by rw [hy, ← h1]; exact b0, fun i hi => lt_of_not_ge fun h => ?_⟩
      have := t2 h; rw [← h1] at this; exact absurd hi.1 (not_lt.2 this)
    · have h2 : 1 ≤ θ v := not_lt.1 fun h => hv ⟨h1, h⟩
      refine .inr ⟨by rw [hy, run_ge h2]; exact b1, fun i hi => lt_of_not_ge fun h => ?_⟩
      exact absurd hi.2 (not_lt.2 (h2.trans (t2 h)))

end MoT.S29N1
