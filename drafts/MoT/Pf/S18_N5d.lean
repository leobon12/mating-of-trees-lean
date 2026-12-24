import MoT.Pf.S18_N5c
import QuantumZipper.Proofs.LQG.CoordChangeMain
import IGBlueprint.Lib.N36_1FinOrd

/-!
# 18.N18.5, near one contact of two lines: from the gate pair to a side chart

`paper/proof.tex`, "Measures tested against the other passage". The reference statement `GateNullChart` gives a test set of
gate pairs, typical for every ordered pair. If a gate chart carries two passages `p` and `q` onto the two lines of such a
pair, then in every chart of the half plane which runs along `p` without meeting it, the contacts of `p` with `q` near the
two given points have no quantum length for almost every field. No change of coordinate of the field is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S18_N5

/-- A set of a smaller open part of the line which has no length there has none on the larger part. -/
lemma qLenOn_null_mono {γ : ℝ} {h : HField} {J J' S : Set ℝ} (hJ' : IsOpen J') (hsub : J' ⊆ J) (hS : S ⊆ J')
    (h0 : qLenOn γ J' h S = 0) : qLenOn γ J h S = 0 := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (lenSeq γ h) ν
  · have e : qLenOn γ J h = H.choose := dite_eq_left H
    have hν := H.choose_spec
    have hr : QuantumZipper.IsVagueLimitOnR J' (lenSeq γ h) (H.choose.restrict J') := by
      refine ⟨?_, fun K hK hKJ => ?_, fun f hf hc hs => ?_⟩
      · rw [Measure.restrict_apply' hJ'.measurableSet, compl_inter_self, measure_empty]
      · exact (Measure.restrict_apply_le _ _).trans_lt (hν.2.1 K hK (hKJ.trans hsub))
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx')]
        exact hν.2.2 f hf hc (hs.trans hsub)
    have H' : ∃ ν, QuantumZipper.IsVagueLimitOnR J' (lenSeq γ h) ν := ⟨_, hr⟩
    have e' : qLenOn γ J' h = H.choose.restrict J' := by
      rw [show qLenOn γ J' h = H'.choose from dite_eq_left H']
      exact QuantumZipper.CoordChange.isVagueLimitOnR_unique hJ' H'.choose_spec hr
    rw [e, ← Measure.restrict_eq_self H.choose hS, ← e']
    exact h0
  · rw [show qLenOn γ J h = 0 from dite_eq_right H]
    rfl

/-- What `GateNullChart` says of one field `H` of a gate pair. -/
def NullOnLines (γ : ℝ) (g : GatePair) (H : HField) : Prop :=
  ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V ⊤ →
    ∀ (F : ℂ → ℂ) (J : Set ℝ) (u : ℝ → ℝ),
      DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
      ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
      IsOpen J → J.OrdConnected → ContinuousOn u J → InjOn u J → MapsTo u J (Ioo 0 1) →
      (∀ x ∈ J, (g.first (γ ^ 2) H).pos (u x) ∈ points V ∧ F x = ψ ((g.first (γ ^ 2) H).pos (u x))) →
      (∀ x ∈ J, ∃ N ∈ 𝓝 (x : ℂ), ∃ I ∈ 𝓝 (u x), ∀ z ∈ N ∩ IGBlueprint.H,
        F z ∉ ψ '' ((g.first (γ ^ 2) H).pos '' I ∩ points V)) →
      ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
        ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
          qLenOn γ J (chg γ hWin F h) (J ∩ u ⁻¹' gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H)) = 0

/-- The test set of gate pairs. -/
def gateTest (γ : ℝ) (g : GatePair) : Set HField := {H | (∃ e, g.ordered (γ ^ 2) e) → NullOnLines γ g H}

lemma typical_gateTest {γ : ℝ} (hR : GateNullChart γ) : Typical (γ ^ 2) (gateTest γ) := by
  intro g _
  by_cases he : ∃ e, g.ordered (γ ^ 2) e
  · obtain ⟨e, he⟩ := he
    filter_upwards [hR e g he] with H hH _
    exact hH
  · exact ae_of_all _ fun H h => absurd h he

/-- A strictly increasing continuous function on an open interval maps it onto a neighbourhood of each value. -/
lemma image_mem_nhds_of_strictMonoOn {τ : ℝ → ℝ} {a b r : ℝ} (hm : StrictMonoOn τ (Ioo a b))
    (hc : ContinuousOn τ (Ioo a b)) (hr : r ∈ Ioo a b) : τ '' Ioo a b ∈ 𝓝 (τ r) := by
  obtain ⟨c, hac, hcr⟩ := exists_between hr.1
  obtain ⟨d, hrd, hdb⟩ := exists_between hr.2
  have hI : Icc c d ⊆ Ioo a b := fun y hy => ⟨hac.trans_le hy.1, hy.2.trans_lt hdb⟩
  have hcd : c ≤ d := (hcr.trans hrd).le
  refine mem_of_superset (Ioo_mem_nhds (hm (hI ⟨le_rfl, hcd⟩) hr hcr) (hm hr (hI ⟨hcd, le_rfl⟩) hrd)) ?_
  exact fun y hy => image_mono (Ioo_subset_Icc_self.trans hI) (intermediate_value_Ioo hcd (hc.mono hI) hy)

/-- What a gate chart carrying `p` onto `v` gives: an open interval about `s` and the increasing change of time on it. -/
lemma carries_interval {C : GateChart} {k s u : ℝ} {p v : Passage} (h : C.carries k p s v u) :
    ∃ a b : ℝ, s ∈ Ioo a b ∧ ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo a b) ∧ ContinuousOn τ (Ioo a b) ∧
      MapsTo τ (Ioo a b) (Ioo 0 1) ∧ (∀ r ∈ Ioo a b, v.pos (τ r) ∈ points C.cap ∧ C.map (v.pos (τ r)) = p.pos r) ∧
      τ s = u ∧ v.gateArc u := by
  obtain ⟨hv, I, hI, -, τ, hτs, -, hm, hc, hpos, -⟩ := h
  have h1 : τ ⁻¹' Ioo 0 1 ∈ 𝓝 s := (hc.continuousAt hI).preimage_mem_nhds (hτs ▸ Ioo_mem_nhds hv.1 hv.2.1)
  obtain ⟨a, b, hs, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hI h1)
  have hsub : Ioo a b ⊆ I := fun r hr => (hab hr).1
  exact ⟨a, b, hs, τ, hm.mono hsub, hc.mono hsub, fun r hr => (hab hr).2, fun r hr => hpos r (hsub hr), hτs, hv⟩

/-- Past the gate arc the line is still in the half plane, as long as a gate chart reads it. -/
lemma mapsTo_past {v : Passage} {τ : ℝ → ℝ} {a b s u r : ℝ} (hv : v.gateArc u) (hs : s ∈ Ioo a b) (hτs : τ s = u)
    (τm : StrictMonoOn τ (Ioo a b)) (τc : ContinuousOn τ (Ioo a b)) (hH : ∀ r ∈ Ioo a b, v.pos (τ r) ∈ IGBlueprint.H)
    (hr : r ∈ Ioo a b) : MapsTo v.pos (Ioc 0 (τ r)) IGBlueprint.H := by
  intro w hw
  rcases le_or_gt w u with h | h
  · exact hv.2.2.2 ⟨hw.1, h⟩
  have hsr : s < r := (τm.lt_iff_lt hs hr).1 (hτs ▸ h.trans_le hw.2)
  have hI : Icc s r ⊆ Ioo a b := fun y hy => ⟨hs.1.trans_le hy.1, hy.2.trans_lt hr.2⟩
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hsr.le (τc.mono hI) ⟨hτs ▸ h.le, hw.2⟩
  exact hH y (hI hy)

/-- **Near one contact.** A gate chart carries `p` and `q` onto the two lines of a tested pair at `s` and `t`. Then there are
neighbourhoods `N` of `s` and `M` of `t` such that in every chart `F` of the half plane which runs along `p` (read at the time
`ρ x`) and does not meet `p` on `N`, the points of `J` at which `p` passes through `q '' M` have no length, for almost every
field. -/
theorem local_null {γ s t u v : ℝ} {g : GatePair} {H : HField} (hH : NullOnLines γ g H) {C : GateChart} {O : Window}
    (hC : C.good O) {p q : Passage} (hp : C.carries (γ ^ 2) p s (g.first (γ ^ 2) H) u)
    (hq : C.carries (γ ^ 2) q t (g.second (γ ^ 2) H) v) {R : Set ℝ} (hR : R ∈ 𝓝 s) :
    ∃ N ∈ 𝓝 s, N ⊆ R ∧ ∃ M ∈ 𝓝 t, ∀ (F : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
      DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
      ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
      IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ N → F x = p.pos (ρ x)) →
      (∀ z ∈ IGBlueprint.H, ∀ r ∈ N, F z ≠ p.pos r) →
      ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
        qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ N ∧ p.pos (ρ x) ∈ q.pos '' M}) = 0 := by
  obtain ⟨a₀, b₀, hs₀, τ, τm₀, τc₀, τu₀, τpos₀, hτs, hgu⟩ := carries_interval hp
  obtain ⟨a, b, hs, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2) hR)
  have h0 : Ioo a b ⊆ Ioo a₀ b₀ := fun r hr => (hab hr).1
  have τm := τm₀.mono h0
  have τc := τc₀.mono h0
  have τu := τu₀.mono_left h0
  have τpos := fun r hr => τpos₀ r (h0 hr)
  obtain ⟨a', b', ht, σ, σm, σc, σu, σpos, hσt, hgv⟩ := carries_interval hq
  have pastτ : ∀ r ∈ Ioo a b, MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 (τ r)) IGBlueprint.H := fun r hr =>
    mapsTo_past hgu hs hτs τm τc (fun y hy => hC.1 (τpos y hy).1) hr
  have pastσ : ∀ r ∈ Ioo a' b', MapsTo (g.second (γ ^ 2) H).pos (Ioc 0 (σ r)) IGBlueprint.H := fun r hr =>
    mapsTo_past hgv ht hσt σm σc (fun y hy => hC.1 (σpos y hy).1) hr
  refine ⟨Ioo a b, Ioo_mem_nhds hs.1 hs.2, fun r hr => (hab hr).2, Ioo a' b', Ioo_mem_nhds ht.1 ht.2,
    fun F J ρ hFd hFi hFc hJ ρc ρi hval hoff J₀ hJ₀ hJJ => ?_⟩
  have hψ : Conf C.map C.cap ⊤ := ⟨hC.2.2.1, hC.2.2.2.1, fun _ _ => by trivial⟩
  -- open intervals of `J` on which `ρ` stays in the neighbourhood
  have hW : IsOpen (J ∩ ρ ⁻¹' Ioo a b) := ρc.isOpen_inter_preimage hJ isOpen_Ioo
  have hloc : ∀ x : ↥(J ∩ ρ ⁻¹' Ioo a b), ∃ c d : ℝ, (x : ℝ) ∈ Ioo c d ∧ Ioo c d ⊆ J ∩ ρ ⁻¹' Ioo a b :=
    fun x => by
      obtain ⟨c, d, hx, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hW.mem_nhds x.2)
      exact ⟨c, d, hx, hcd⟩
  choose c d hx hcd using hloc
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => Ioo (c x) (d x)) fun _ => isOpen_Ioo
  have key : ∀ x ∈ T, ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
      qLenOn γ (Ioo (c x) (d x)) (chg γ hWin F h)
        (Ioo (c x) (d x) ∩ (τ ∘ ρ) ⁻¹' gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H)) = 0 := by
    intro x _
    have hsub : Ioo (c x) (d x) ⊆ J := fun y hy => (hcd x hy).1
    have hmaps : MapsTo ρ (Ioo (c x) (d x)) (Ioo a b) := fun y hy => (hcd x hy).2
    refine hH C.cap C.map hψ F _ (τ ∘ ρ) hFd hFi
      (hFc.mono (union_subset_union_right _ (image_mono hsub))) isOpen_Ioo ordConnected_Ioo
      (τc.comp (ρc.mono hsub) hmaps) (τm.injOn.comp (ρi.mono hsub) hmaps) (τu.comp hmaps) ?_ ?_ J₀ hJ₀ (hsub.trans hJJ)
    · intro y hy
      refine ⟨(τpos _ (hmaps hy)).1, ?_⟩
      rw [hval y (hsub hy) (hmaps hy)]
      exact (τpos _ (hmaps hy)).2.symm
    · intro y hy
      refine ⟨univ, univ_mem, τ '' Ioo a b, image_mem_nhds_of_strictMonoOn τm τc (hmaps hy), fun z hz hc => ?_⟩
      obtain ⟨_, ⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, -⟩, hzw⟩ := hc
      exact hoff z hz.2 r hr (hzw.symm.trans (τpos r hr).2)
  filter_upwards [(ae_ball_iff hT).2 key] with h hh he
  have hcover : J ∩ {x | ρ x ∈ Ioo a b ∧ p.pos (ρ x) ∈ q.pos '' Ioo a' b'} ⊆
      ⋃ x ∈ T, Ioo (c x) (d x) ∩ {y | p.pos (ρ y) ∈ q.pos '' Ioo a' b'} := by
    rintro y ⟨hyJ, hyN, hyq⟩
    have : y ∈ ⋃ x, Ioo (c x) (d x) := mem_iUnion.2 ⟨⟨y, hyJ, hyN⟩, hx _⟩
    rw [← hTU] at this
    simp only [mem_iUnion] at this ⊢
    obtain ⟨x, hxT, hxy⟩ := this
    exact ⟨x, hxT, hxy, hyq⟩
  refine measure_mono_null hcover ((measure_biUnion_null_iff hT).2 fun x hxT => ?_)
  refine qLenOn_null_mono isOpen_Ioo (fun y hy => (hcd x hy).1) inter_subset_left
    (measure_mono_null ?_ (hh x hxT he))
  rintro y ⟨hy, r, hr, hrq⟩
  have hyN : ρ y ∈ Ioo a b := (hcd x hy).2
  have e : (g.first (γ ^ 2) H).pos (τ (ρ y)) = (g.second (γ ^ 2) H).pos (σ r) :=
    hC.2.2.2.1 (τpos _ hyN).1 (σpos r hr).1 (by rw [(τpos _ hyN).2, (σpos r hr).2, hrq])
  exact ⟨hy, τu hyN, pastτ _ hyN, σ r, σu hr, pastσ r hr, e⟩

/-- The same from the outcome of `orderedGates` with the test `gateTest`. -/
theorem local_null_of_sideGate {γ s t : ℝ} {O : Window} {h₀ : Fld O} {p q : Passage} {e : Side}
    (H : IGBlueprint.Lib.N36_1Fin.SideGate (γ ^ 2) (gateTest γ) h₀ p q s t e) {R : Set ℝ} (hR : R ∈ 𝓝 s) :
    ∃ N ∈ 𝓝 s, N ⊆ R ∧ ∃ M ∈ 𝓝 t, ∀ (F : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
      DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
      ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
      IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ N → F x = p.pos (ρ x)) →
      (∀ z ∈ IGBlueprint.H, ∀ r ∈ N, F z ≠ p.pos r) →
      ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
        qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ N ∧ p.pos (ρ x) ∈ q.pos '' M}) = 0 := by
  obtain ⟨g, H', C, u, v, n, hg, hT, -, hC, -, hp, hq, -⟩ := H
  exact local_null (hT ⟨e, hg⟩) hC hp hq hR

/-- **Countably many contacts suffice.** If near each pair of times of `G` the contacts have no length in every fixed chart, then
the times of `p` in the open set `R` which belong to a pair of `G` have no length in every chart running along `p` on `R`. -/
theorem null_of_local {γ : ℝ} {p q : Passage} {R : Set ℝ} (G : Set (ℝ × ℝ))
    (hG : ∀ a ∈ G, a.1 ∈ R → ∃ N ∈ 𝓝 a.1, N ⊆ R ∧ ∃ M ∈ 𝓝 a.2, ∀ (F : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
      DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
      ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
      IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ N → F x = p.pos (ρ x)) →
      (∀ z ∈ IGBlueprint.H, ∀ r ∈ N, F z ≠ p.pos r) →
      ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
        qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ N ∧ p.pos (ρ x) ∈ q.pos '' M}) = 0)
    (F : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ) (hFd : DifferentiableOn ℂ F IGBlueprint.H) (hFi : InjOn F IGBlueprint.H)
    (hFc : ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J)) (hJ : IsOpen J) (ρc : ContinuousOn ρ J)
    (ρi : InjOn ρ J) (hval : ∀ x ∈ J, ρ x ∈ R → F x = p.pos (ρ x))
    (hoff : ∀ z ∈ IGBlueprint.H, ∀ r ∈ R, F z ≠ p.pos r) :
    ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
        qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ R ∧ ∃ r, (ρ x, r) ∈ G ∧ p.pos (ρ x) = q.pos r}) = 0 := by
  intro J₀ hJ₀ hJJ
  let I := {a : ℝ × ℝ // a ∈ G ∧ a.1 ∈ R}
  choose N hN hNR M hM hnull using fun a : I => hG a.1 a.2.1 a.2.2
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : I => interior (N a) ×ˢ interior (M a)) fun _ => isOpen_interior.prod isOpen_interior
  have key : ∀ a ∈ T, ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
      qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ N a ∧ p.pos (ρ x) ∈ q.pos '' M a}) = 0 := fun a _ =>
    hnull a F J ρ hFd hFi hFc hJ ρc ρi (fun x hx h => hval x hx (hNR a h)) (fun z hz r hr => hoff z hz r (hNR a hr))
      J₀ hJ₀ hJJ
  filter_upwards [(ae_ball_iff hT).2 key] with h hh he
  refine measure_mono_null (t := ⋃ a ∈ T, J ∩ {x | ρ x ∈ N a ∧ p.pos (ρ x) ∈ q.pos '' M a}) ?_
    ((measure_biUnion_null_iff hT).2 fun a ha => hh a ha he)
  rintro x ⟨hxJ, hxR, r, hrG, hr⟩
  have : (ρ x, r) ∈ ⋃ a : I, interior (N a) ×ˢ interior (M a) :=
    mem_iUnion.2 ⟨⟨(ρ x, r), hrG, hxR⟩, mem_interior_iff_mem_nhds.2 (hN ⟨(ρ x, r), hrG, hxR⟩),
      mem_interior_iff_mem_nhds.2 (hM ⟨(ρ x, r), hrG, hxR⟩)⟩
  rw [← hTU] at this
  simp only [mem_iUnion] at this ⊢
  obtain ⟨a, haT, ha⟩ := this
  exact ⟨a, haT, hxJ, interior_subset ha.1, r, interior_subset ha.2, hr.symm⟩

/-- **The fresh contacts of two sheet lines have no length.** For almost every pair of lines, in every chart of the half
plane running along the first passage, the times of the chart at which it has a fresh contact with the second on the side `e`
(in the sense of `orderedGates`) have no length for almost every field. -/
theorem null_fresh {γ : ℝ} (hR' : GateNullChart γ) (hk : flowing (γ ^ 2)) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (O : Window) (d c : Background) (p q : Seed) (l j : Sheet) (θ φ : ℝ)
    (h₁ : Ω → Fld d.U) (h₂ : Ω → Fld c.U) (X Y : Ω → Ray)
    (hl : OnSheet P (γ ^ 2) d p θ h₁ X O l) (hj : OnSheet P (γ ^ 2) c q φ h₂ Y O j) :
    ∀ᵐ x ∂P, l.field O p (h₁ x) = j.field O q (h₂ x) → ∀ (m n : ℤ) (e : Side),
      let A := Passage.fromRay d.U l.z (X x) p θ m
      let B := Passage.fromRay c.U j.z (Y x) q φ n
      let G : Set (ℝ × ℝ) := {a | A.freshAt B a.1 a.2 ∧ A.pos a.1 ∈ points O ∧ l.marked d.U (X x) a.1 m ∧
        j.marked c.U (Y x) a.2 n ∧ ¬ A.sameIn B a.1 a.2 ∧ A.onSide B a.1 a.2 e ∧ A.noCommonNear B a.1 a.2}
      ∀ (R : Set ℝ), IsOpen R → ∀ (F : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
        DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
        ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
        IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ x ∈ J, ρ x ∈ R → F x = A.pos (ρ x)) →
        (∀ z ∈ IGBlueprint.H, ∀ r ∈ R, F z ≠ A.pos r) →
        ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
          ∀ᵐ h ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin F h) →
            qLenOn γ J (chg γ hWin F h) (J ∩ {x | ρ x ∈ R ∧ ∃ r, (ρ x, r) ∈ G ∧ A.pos (ρ x) = B.pos r}) = 0 := by
  filter_upwards [IGBlueprint.Lib.N36_1Fin.orderedGates hk P O d c p q l j θ φ h₁ h₂ X Y inferInstance hl hj
    (gateTest γ) (typical_gateTest hR')] with x hx hfield m n e A B G R hR F J ρ
  refine null_of_local G (fun a ha haR => ?_) F J ρ
  obtain ⟨hf, hO, hl', hj', hsame, hside, hnear⟩ := ha
  exact local_null_of_sideGate (hx hfield m n a.1 a.2 hf hO hl' hj' hsame e hside hnear) (hR.mem_nhds haR)

end MoT.Pf.S18_N5
