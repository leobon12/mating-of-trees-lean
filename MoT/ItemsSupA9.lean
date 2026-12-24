import MoT.ItemsSupA7

/-!
# Supplement to item 1.11, part 2: the embedding of Definition 4.10

The scale is read from the field: the last zero of the radial part `X(x)`, `x = log|z|`, of the field with `Q log|z|` added. In the embedding of
Definition 4.10 of the paper this last zero is `x = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full

namespace Sup

open MoT.Pf.S23_T9 (tst fn av meas_fn chg_tst tendsto_av integral_gR tst_apply ae_lat_all)
open MoT.Pf.S17_N17_3b (gR contOn_gR locInt)

/-- The radial part of the field at the radius `e^x`, as a limit of averages. -/
def rd (γ : ℝ) (h : PlaneField) (x : ℝ) : ℝ := limUnder atTop fun n => fn γ h n x

theorem measurable_rd (γ x : ℝ) : Measurable fun h : PlaneField => rd γ h x :=
  (StronglyMeasurable.limUnder fun n => (meas_fn γ n x).stronglyMeasurable).measurable

/-- `X` is the radial part, it is zero at `l` and positive after `l`. -/
structure LastAt (γ : ℝ) (h : PlaneField) (X : ℝ → ℝ) (l : ℝ) : Prop where
  cont : Continuous X
  lim : ∀ x, Tendsto (fun n => fn γ h n x) atTop (𝓝 (X x))
  zero : X l = 0
  pos : ∀ x, l < x → 0 < X x

/-- After the rational `a` the radial part is positive, uniformly on bounded sets. -/
def Aft (γ : ℝ) (h : PlaneField) (a : ℚ) : Prop := ∀ M : ℕ, ∃ j : ℕ, ∀ q : ℚ, a ≤ q → (q : ℝ) ≤ M → 1 / ((j : ℝ) + 1) ≤ rd γ h q

/-- The last zero, as a Borel function of the field. -/
def lastX (γ : ℝ) (h : PlaneField) : ℝ := (⨅ a : ℚ, if Aft γ h a then ((a : ℝ) : EReal) else ⊤).toReal

theorem measurable_lastX (γ : ℝ) : Measurable (lastX γ) := by
  refine measurable_ereal_toReal.comp (Measurable.iInf fun a => Measurable.ite ?_ measurable_const measurable_const)
  have e : {h : PlaneField | Aft γ h a} = ⋂ M : ℕ, ⋃ j : ℕ, ⋂ q : ℚ, ⋂ _ : a ≤ q, ⋂ _ : (q : ℝ) ≤ M,
      {h | 1 / ((j : ℝ) + 1) ≤ rd γ h q} := by
    ext h; simp only [Aft, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_rd γ q)

theorem LastAt.rd {γ : ℝ} {h : PlaneField} {X : ℝ → ℝ} {l : ℝ} (H : LastAt γ h X l) (x : ℝ) : rd γ h x = X x := (H.lim x).limUnder_eq

theorem LastAt.aft {γ : ℝ} {h : PlaneField} {X : ℝ → ℝ} {l : ℝ} (H : LastAt γ h X l) (a : ℚ) : Aft γ h a ↔ l < a := by
  constructor
  · intro h1
    by_contra h2
    rw [not_lt] at h2
    obtain ⟨M, hM⟩ := exists_nat_gt l
    obtain ⟨j, hj⟩ := h1 M
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hδX⟩ := Metric.continuousAt_iff.1 (H.cont.continuousAt (x := l)) _ hj0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hM (lt_add_of_pos_right l hδ))
    have h3 := hj q (by exact_mod_cast h2.trans hq1.le) (hq2.trans_le (min_le_left _ _)).le
    have h4 : dist (q : ℝ) l < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]
      have := hq2.trans_le (min_le_right _ _); linarith
    have h5 := hδX h4
    rw [H.zero, Real.dist_0_eq_abs] at h5
    rw [H.rd] at h3
    exact absurd h3 (not_le.2 ((le_abs_self _).trans_lt h5))
  · intro h1 M
    rcases (Icc (a : ℝ) M).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun q h2 h3 => absurd (show (q : ℝ) ∈ Icc (a : ℝ) M from ⟨by exact_mod_cast h2, h3⟩) (he ▸ notMem_empty _)⟩
    · obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn hne H.cont.continuousOn
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (H.pos m (h1.trans_le hm.1))
      exact ⟨j, fun q h2 h3 => by rw [H.rd]; exact hj.le.trans (hmin (show (q : ℝ) ∈ Icc (a : ℝ) M from ⟨by exact_mod_cast h2, h3⟩))⟩

theorem LastAt.lastX {γ : ℝ} {h : PlaneField} {X : ℝ → ℝ} {l : ℝ} (H : LastAt γ h X l) : lastX γ h = l := by
  have e : (⨅ a : ℚ, if Aft γ h a then ((a : ℝ) : EReal) else ⊤) = (l : EReal) := by
    refine le_antisymm ?_ (le_iInf fun a => ?_)
    · refine EReal.le_of_forall_lt_iff_le.1 fun w hw => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hw)
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((H.aft q).2 hq1)]
      exact_mod_cast hq2.le
    · split_ifs with h1
      · exact_mod_cast ((H.aft a).1 h1).le
      · exact le_top
  rw [Sup.lastX, e, EReal.toReal_coe]

/-- The last zero after `z ↦ a z`. -/
theorem LastAt.move {γ : ℝ} {h : PlaneField} {X : ℝ → ℝ} {l : ℝ} (H : LastAt γ h X l) {a : ℂ} (ha : a ≠ 0) :
    LastAt γ (chg γ ⊤ (fun z => a⁻¹ * z) h) (fun x => X (x - Real.log ‖a‖)) (l + Real.log ‖a‖) := by
  refine ⟨H.cont.comp (continuous_id.sub continuous_const), fun x => ?_, ?_, fun x hx => H.pos _ (by linarith)⟩
  · have e : ∀ n, fn γ (chg γ ⊤ (fun z => a⁻¹ * z) h) n x = fn γ h n (x - Real.log ‖a‖) := fun n => by
      have h1 := chg_tst γ (inv_ne_zero ha) h n x
      rw [norm_inv, Real.log_inv, ← sub_eq_add_neg] at h1
      show chg γ ⊤ (mulChart a⁻¹) h (tst n x) + _ = h _ + _
      rw [h1]; ring
    simp only [e]
    exact H.lim _
  · show X (l + Real.log ‖a‖ - Real.log ‖a‖) = 0
    rw [add_sub_cancel_right, H.zero]

/-- **The field in the embedding of Definition 4.10** has the last zero of its radial part at `x = 0`. -/
theorem ae_lastAt {γ d : ℝ} (hd : 0 ≤ d) : ∀ᵐ p ∂fieldSample ⊤ latC, LastAt γ (radField γ (Anc.lastZero 1 d p.1) p.2) (Anc.lastZero 1 d p.1) 0 := by
  have h1 := S04L4.ae_sample (U := ⊤) (G := latC) ((S04L4.mp_hp 1 d).quasiMeasurePreserving.ae (S04L4.ae_Gd one_pos hd))
  have h2 := S04L4.ae_sample (U := ⊤) (G := latC) (S04B1.ae_zero 1 d)
  have h3 := S04L4.ae_sample (U := ⊤) (G := latC) (MoT.Pf.S23_I1r.ae_int_gz γ d)
  have h4 : ∀ᵐ p ∂fieldSample ⊤ latC, ∀ n s, p.2 (tst n s) = 0 := Measure.quasiMeasurePreserving_snd.ae ae_lat_all
  filter_upwards [h1, h2, h3, h4] with p g hz hi hY
  have hX : Continuous (Anc.lastZero 1 d p.1) := by rw [S04L4.lastZero_eq hz]; exact map_continuous _
  refine ⟨hX, fun x => ?_, ?_, fun x hx => ?_⟩
  · have hloc : LocallyIntegrableOn (gR γ (Anc.lastZero 1 d p.1)) (points (⊤ : Window)) :=
      (locInt (contOn_gR γ hX) hi).locallyIntegrableOn _
    have e : ∀ n, fn γ (radField γ (Anc.lastZero 1 d p.1) p.2) n x = av (Anc.lastZero 1 d p.1) n x := fun n => by
      have e1 : radField γ (Anc.lastZero 1 d p.1) p.2 (tst n x) = p.2 (tst n x) + regular ⊤ (gR γ (Anc.lastZero 1 d p.1)) (tst n x) := rfl
      rw [fn, e1, hY n x, IGBlueprint.Lib.N25_2.regular_apply hloc, zero_add]
      simp only [tst_apply]
      rw [integral_gR γ hX]
      ring
    simp only [e]
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    exact (tendsto_av hX M).tendsto_at (abs_lt.1 hM)
  · show (if (0 : ℝ) ≤ 0 then condPos 1 d p.1.2.1 (0 : ℝ).toNNReal else _) = 0
    rw [ite_eq_left le_rfl, Real.toNNReal_zero, hz.2]
  · show 0 < (if (0 : ℝ) ≤ x then condPos 1 d p.1.2.1 x.toNNReal else _)
    rw [ite_eq_left hx.le]
    exact g.pos _ (Real.toNNReal_pos.2 hx)

end Sup

/-- **The law of the field of a `γ`-quantum cone in the embedding of Definition 4.10** (page 79 of the paper), with `α = γ`, that is of weight
`4 - γ²`. The field is `X(log|z|) - Q log|z|` plus the projection of a whole-plane free field to the functions with mean zero on all circles about
`0`. The path `s ↦ X(-s)` is the process `A_s` of the definition, with `Q s` left out: for `s ≥ 0` a Brownian motion with drift `-(Q - γ)`, and for
`s < 0`, in the variable `-s`, a Brownian motion with drift `Q - γ` conditioned to stay positive. So the last zero of `X` is `0`. -/
def lastZeroCone (γ : ℝ) : Measure PlaneField :=
  (fieldSample ⊤ latC).map fun p => radField γ (Anc.lastZero 1 (Q γ - γ) p.1) p.2

/-- **Theorem 1.11 with the embedding of the paper** (page 29: "the pair `(L, R)` a.s. determines both `η'` and `h` (up to a rigid rotation of the
complex plane about the origin)"). The scale is fixed as in Definition 4.10 (page 79).

*In Lean:* the field `h` has the law `lastZeroCone γ` of Definition 4.10, and `ξ` is an independent space-filling `SLE_{κ'}`. Then `h` is a
`γ`-quantum cone, so that items 1.9 to 1.12 hold for `(h, ξ)` (`AnyCoupled`), and `(h, η) = G(L, R)` up to a rotation, almost surely. The Borel map
`G` is chosen before the probability space.

*Difference from the paper.* None. -/
theorem item_1_11_lastZero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField) (ξ : Ω → Contour),
        HasLawOn P h (lastZeroCone γ) → HasLawOn P ξ (curveLaw γ) → IndepFun h ξ P →
          let η := fun x => quantumCurve γ (h x) (ξ x)
          AnyCoupled γ P h ξ ∧ ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hd : coneDrift γ (4 - γ ^ 2) = Q γ - γ := (Anc.drift_disk hγ.1.ne').2
  have hd0 : 0 < Q γ - γ := hd ▸ S04L4.coneDrift_pos hγ hW
  have hS : Measurable fun p : PlaneField × Contour => Real.exp (Sup.lastX γ p.1) :=
    Real.measurable_exp.comp ((Sup.measurable_lastX γ).comp measurable_fst)
  obtain ⟨G, hG, H⟩ := item_1_11_any_scale γ hγ (fun p => Real.exp (Sup.lastX γ p.1)) hS
  refine ⟨G, hG, fun {Ω} _ P _ h ξ hh hξ hi => ?_⟩
  intro η
  have hF := (S04L4.lastZero_law γ ⊤ latC 1 (Q γ - γ)).1
  have hC : AnyCoupled γ P h ξ := by
    refine ⟨inferInstance, hh.1, ⟨(S04L4.measurable_sphere γ).comp_aemeasurable hh.1, ?_⟩, hξ, hi⟩
    have h1 := S04L4.cone_lastZero_aux hγ hW
    rw [hd] at h1
    have hM := S04L4.measurable_sphere γ
    have e1 := AEMeasurable.map_map_of_aemeasurable hM.aemeasurable hh.1
    have e2 := AEMeasurable.map_map_of_aemeasurable hM.aemeasurable hF
    rw [hh.2] at e1
    exact e1.symm.trans (e2.trans h1.2)
  refine ⟨hC, H P h ξ hC ?_⟩
  have key : ∀ᵐ g ∂lastZeroCone γ, ∀ a : ℂ, a ≠ 0 → Real.exp (Sup.lastX γ (chg γ ⊤ (fun z => a⁻¹ * z) g)) = ‖a‖ := by
    have h0 : ∀ᵐ p ∂fieldSample ⊤ latC, ∀ a : ℂ, a ≠ 0 →
        Real.exp (Sup.lastX γ (chg γ ⊤ (fun z => a⁻¹ * z) (radField γ (Anc.lastZero 1 (Q γ - γ) p.1) p.2))) = ‖a‖ := by
      filter_upwards [Sup.ae_lastAt (γ := γ) hd0.le] with p hp a ha
      rw [(hp.move ha).lastX, zero_add, Real.exp_log (norm_pos_iff.2 ha)]
    unfold lastZeroCone
    rw [Measure.map_congr hF.ae_eq_mk]
    refine IGBlueprint.Lib.AeFactor.ae_map_of_ae hF.measurable_mk ?_
    filter_upwards [h0, hF.ae_eq_mk] with p hp he
    rwa [← he]
  exact ae_of_ae_map hh.1 (by rw [hh.2]; exact key)

end MoT.Items
