/- Locality of the closed walk between two seeds: if two families of flow lines have the same
exit pieces from a disk and the walk of the first stays well inside it, the two walks agree.
Exchanging the seeds does not change the points of the walk or those it winds around. -/
import MoT.Pf.S23_P3a
import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinLeast
import IGBlueprint.Lib.N31_2FinNet
import IGBlueprint.Lib.N32_1FinOrd

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S23_P3b

open IGBlueprint IGBlueprint.Lib Set Filter Topology
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open MoT.Pf.S23_P3a
open IGBlueprint.Lib.N4_3Rep (Phi)
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_strictMono)
open scoped unitInterval

/-- `G` is an increasing change of time from `x` on `(-∞, a]` to `y` on `(-∞, b]`. -/
structure Change (x y : ℝ → ℂ) (a b : ℝ) (G H : ℝ → ℝ) : Prop where
  mono : StrictMonoOn G (Iic a)
  cont : ContinuousOn G (Iic a)
  top : G a = b
  pos : ∀ r ≤ a, y (G r) = x r
  left : ∀ r ≤ a, H (G r) = r
  inv_mono : StrictMonoOn H (Iic b)
  inv_cont : ContinuousOn H (Iic b)
  inv_top : H b = a
  right : ∀ q ≤ b, G (H q) = q

theorem Change.symm {x y : ℝ → ℂ} {a b : ℝ} {G H : ℝ → ℝ} (A : Change x y a b G H) :
    Change y x b a H G := by
  refine ⟨A.inv_mono, A.inv_cont, A.inv_top, fun q hq => ?_, A.right, A.mono, A.cont, A.top,
    A.left⟩
  have h1 : H q ≤ a := by
    have := A.inv_mono.monotoneOn hq self_mem_Iic hq
    rwa [A.inv_top] at this
  have h2 := A.pos (H q) h1
  rw [A.right q hq] at h2
  exact h2.symm

theorem Change.le_top {x y : ℝ → ℂ} {a b : ℝ} {G H : ℝ → ℝ} (A : Change x y a b G H) {r : ℝ}
    (hr : r ≤ a) : G r ≤ b := by
  have := A.mono.monotoneOn hr self_mem_Iic hr
  rwa [A.top] at this

theorem Change.lt_top {x y : ℝ → ℂ} {a b : ℝ} {G H : ℝ → ℝ} (A : Change x y a b G H) {r : ℝ}
    (hr : r < a) : G r < b := by
  have := A.mono hr.le self_mem_Iic hr
  rwa [A.top] at this

theorem change_of_iso {x y : ℝ → ℂ} {a b : ℝ} (g : Iic a ≃o Iic b)
    (h : ∀ r : Iic a, y (g r) = x r) : ∃ G H, Change x y a b G H := by
  have key : ∀ {a b : ℝ} (g : Iic a ≃o Iic b), ∃ G : ℝ → ℝ, (∀ r : Iic a, G r = g r) ∧
      StrictMonoOn G (Iic a) ∧ ContinuousOn G (Iic a) ∧ G a = b := by
    intro a b g
    refine ⟨fun r => g ⟨min r a, min_le_right r a⟩, fun r => ?_, fun r hr s hs hrs => ?_, ?_, ?_⟩
    · have : (⟨min (r : ℝ) a, min_le_right _ a⟩ : Iic a) = r := Subtype.ext (min_eq_left r.2)
      simp only [this]
    · have h' : (⟨min r a, min_le_right r a⟩ : Iic a) < ⟨min s a, min_le_right s a⟩ := by
        show min r a < min s a
        rw [min_eq_left (show r ≤ a from hr), min_eq_left (show s ≤ a from hs)]
        exact hrs
      exact g.strictMono h'
    · exact (continuous_subtype_val.comp (g.continuous.comp
        ((continuous_id.min continuous_const).subtype_mk _))).continuousOn
    · have htop : g ⟨a, self_mem_Iic⟩ = ⟨b, self_mem_Iic⟩ := by
        refine le_antisymm (g _).2 ?_
        have h1 : g.symm ⟨b, self_mem_Iic⟩ ≤ ⟨a, self_mem_Iic⟩ := (g.symm _).2
        have h2 := g.monotone h1
        rwa [g.apply_symm_apply] at h2
      have : (⟨min a a, min_le_right a a⟩ : Iic a) = ⟨a, self_mem_Iic⟩ :=
        Subtype.ext (min_self a)
      show ((g ⟨min a a, _⟩ : Iic b) : ℝ) = b
      rw [this, htop]
  obtain ⟨G, hG, hGm, hGc, hGt⟩ := key g
  obtain ⟨H, hH, hHm, hHc, hHt⟩ := key g.symm
  refine ⟨G, H, hGm, hGc, hGt, fun r hr => ?_, fun r hr => ?_, hHm, hHc, hHt, fun q hq => ?_⟩
  · rw [hG ⟨r, hr⟩]
    exact h ⟨r, hr⟩
  · rw [hG ⟨r, hr⟩, hH (g ⟨r, hr⟩), g.symm_apply_apply]
  · rw [hH ⟨q, hq⟩, hG (g.symm ⟨q, hq⟩), g.apply_symm_apply]

theorem mat_base {s t : ℝ} (e : Ici s ≃o Ici t) :
    (e ⟨s, self_mem_Ici⟩ : ℝ) = t := by
  refine le_antisymm ?_ (e _).2
  have h1 : (⟨s, self_mem_Ici⟩ : Ici s) ≤ e.symm ⟨t, self_mem_Ici⟩ := (e.symm _).2
  have h2 := e.monotone h1
  rwa [e.apply_symm_apply] at h2

theorem mat_eq {x y : ℝ → ℂ} {s t : ℝ} (h : Mat x y s t) : x s = y t := by
  obtain ⟨e, he⟩ := h
  have := he ⟨s, self_mem_Ici⟩
  rw [mat_base e] at this
  exact this.symm

theorem mat_symm {x y : ℝ → ℂ} {s t : ℝ} (h : Mat x y s t) : Mat y x t s := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun r => ?_⟩
  have := he (e.symm r)
  rw [e.apply_symm_apply] at this
  exact this.symm

/-- A merger before the two cut times is carried over by the changes of time. -/
theorem mat_change {x y x' y' : ℝ → ℂ} {u v : ℂ} {a b c d s t : ℝ} {G H G₂ H₂ : ℝ → ℝ}
    (hx : Ridge x' u) (hy : Ridge y' v) (hcr : ∀ p q, x' p = y' q → CR x' y' p q)
    (A : Change x x' a b G H) (B : Change y y' c d G₂ H₂) (h : Mat x y s t) (hs : s < a)
    (ht : t < c) : Mat x' y' (G s) (G₂ t) := by
  refine mat_of_rule hx hy hcr ?_
  obtain ⟨e, he⟩ := h
  have hbase := mat_base e
  set E : ℝ → ℝ := fun r => e ⟨max r s, le_max_right r s⟩ with hE
  have hEr : ∀ r (hr : s ≤ r), E r = e ⟨r, hr⟩ := fun r hr => by
    have : (⟨max r s, le_max_right r s⟩ : Ici s) = ⟨r, hr⟩ := Subtype.ext (max_eq_left hr)
    simp only [hE, this]
  have hEm : StrictMonoOn E (Ici s) := by
    intro p hp q hq hpq
    rw [hEr p hp, hEr q hq]
    exact e.strictMono (show (⟨p, hp⟩ : Ici s) < ⟨q, hq⟩ from hpq)
  have hEc : Continuous E := continuous_subtype_val.comp (e.continuous.comp
    ((continuous_id.max continuous_const).subtype_mk _))
  have hEs : E s = t := by rw [hEr s le_rfl]; exact hbase
  set r₁ : ℝ := min a (e.symm ⟨c, ht.le⟩) with hr₁
  have hsr : s < r₁ := by
    refine lt_min hs (lt_of_le_of_ne (e.symm ⟨c, ht.le⟩).2 fun hh => ?_)
    have h1 : e.symm ⟨c, ht.le⟩ = ⟨s, self_mem_Ici⟩ := Subtype.ext hh.symm
    have h2 := congrArg (fun z => ((e z : Ici t) : ℝ)) h1
    simp only [e.apply_symm_apply] at h2
    rw [hbase] at h2
    exact ht.ne' h2
  have hra : r₁ ≤ a := min_le_left _ _
  have hEtop : ∀ r, s ≤ r → r ≤ r₁ → E r ≤ c := fun r hsr' hr => by
    rw [hEr r hsr']
    have h1 : (⟨r, hsr'⟩ : Ici s) ≤ e.symm ⟨c, ht.le⟩ := le_trans (show r ≤ (e.symm ⟨c, ht.le⟩ : ℝ) from le_trans hr (min_le_right _ _)) le_rfl
    have h2 := e.monotone h1
    rw [e.apply_symm_apply] at h2
    exact h2
  have hGs : G s < G r₁ := A.mono hs.le hra hsr
  have hGr : G r₁ ≤ b := A.le_top hra
  have hH : ∀ q ∈ Icc (G s) (G r₁), H q ∈ Icc s r₁ := fun q hq => by
    have hqb : q ≤ b := hq.2.trans hGr
    have h1 := A.inv_mono.monotoneOn (A.le_top hs.le) hqb hq.1
    have h2 := A.inv_mono.monotoneOn hqb hGr hq.2
    rw [A.left s hs.le] at h1
    rw [A.left r₁ hra] at h2
    exact ⟨h1, h2⟩
  have hEH : ∀ q ∈ Icc (G s) (G r₁), E (H q) ≤ c := fun q hq =>
    hEtop _ (hH q hq).1 (hH q hq).2
  refine ⟨G r₁, hGs, fun q => G₂ (E (H q)), ?_, ?_, ?_, ?_⟩
  · show G₂ (E (H (G s))) = G₂ t
    rw [A.left s hs.le, hEs]
  · refine B.cont.comp ?_ hEH
    exact hEc.comp_continuousOn (A.inv_cont.mono fun q hq => hq.2.trans hGr)
  · intro p hp q hq hpq
    have h1 : H p < H q := A.inv_mono (hp.2.trans hGr) (hq.2.trans hGr) hpq
    have h2 : E (H p) < E (H q) := hEm (hH p hp).1 (hH q hq).1 h1
    exact B.mono (hEH p hp) (hEH q hq) h2
  · intro q hq
    have hqb : q ≤ b := hq.2.trans hGr
    have h1 : y' (G₂ (E (H q))) = y (E (H q)) := B.pos _ (hEH q hq)
    have h2 : y (E (H q)) = x (H q) := by
      rw [hEr _ (hH q hq).1]
      exact he ⟨H q, (hH q hq).1⟩
    have h3 : x' (G (H q)) = x (H q) := A.pos _ ((hH q hq).2.trans hra)
    rw [A.right q hqb] at h3
    rw [h1, h2, h3]

/-- The least merger is carried over by the changes of time. -/
theorem least_change {x y x' y' : ℝ → ℂ} {u v : ℂ} {a b c d s t : ℝ} {G H G₂ H₂ : ℝ → ℝ}
    (hx : Ridge x u) (hy : Ridge y v) (hx' : Ridge x' u) (hy' : Ridge y' v)
    (hcr : ∀ p q, x p = y q → CR x y p q) (hcr' : ∀ p q, x' p = y' q → CR x' y' p q)
    (A : Change x x' a b G H) (B : Change y y' c d G₂ H₂) (h : Mat x y s t)
    (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t') (hs : s < a) (ht : t < c)
    (hex : ∃ s' t', Mat x' y' s' t' ∧ ∀ p q, Mat x' y' p q → s' ≤ p ∧ t' ≤ q) :
    Mat x' y' (G s) (G₂ t) ∧ ∀ p q, Mat x' y' p q → G s ≤ p ∧ G₂ t ≤ q := by
  have h1 := mat_change hx' hy' hcr' A B h hs ht
  refine ⟨h1, fun p q hpq => ?_⟩
  obtain ⟨s1, t1, h2, h3⟩ := hex
  have h4 := h3 _ _ h1
  have h5 : s1 < b := h4.1.trans_lt (A.lt_top hs)
  have h6 : t1 < d := h4.2.trans_lt (B.lt_top ht)
  have h7 := hl _ _ (mat_change hx hy hcr A.symm B.symm h2 h5 h6)
  have h8 : G s ≤ s1 := by
    have h9 : H s1 ≤ a := A.symm.le_top h5.le
    have := A.mono.monotoneOn hs.le h9 h7.1
    rwa [A.right s1 h5.le] at this
  have h9 : G₂ t ≤ t1 := by
    have h10 : H₂ t1 ≤ c := B.symm.le_top h6.le
    have := B.mono.monotoneOn ht.le h10 h7.2
    rwa [B.right t1 h6.le] at this
  have h11 := h3 p q hpq
  exact ⟨h8.trans h11.1, h9.trans h11.2⟩

theorem rawOf_pathX {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) : N5_2.rawOf (pathX x z) = rawX h := by
  have hex : ∃ p : RawCurve, ∀ u : I, p u = pathX x z u := ⟨rawX h, fun _ => rfl⟩
  ext u
  exact Classical.epsilon_spec hex u

/-- The path of `x` up to the capacity time `s`, on the unit interval. -/
def stop {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) (s : ℝ) : RawCurve :=
  ⟨fun v => pathX x z (sig s * v),
    h.cont_path.comp (continuous_const.mul continuous_subtype_val)⟩

theorem part_crv {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) (s : ℝ) :
    (crv x z).part 0 (ck h s) = Curve.ofRaw (stop h s) := by
  have hF : ContinuousOn (pathX x z) I := h.cont_path.continuousOn
  have hr := rawOf_pathX h
  have hL : 0 < Curve.clock (N5_2.rawOf (pathX x z)) 1 := by
    rw [hr]
    exact clock_pos h
  have e : ck h s = (Phi (N5_2.rawOf (pathX x z)) (sg s) : ℝ) := by
    rw [hr]
    rfl
  have hs : 0 < (Phi (N5_2.rawOf (pathX x z)) (sg s) : ℝ) := e ▸ (ck_mem h s).1
  rw [e]
  show (Curve.ofFun (pathX x z)).part 0 _ = _
  rw [N1_1J.part0_Phi hF hL (sg s) hs]
  exact N17_2Chart.ofFun_eq fun _ => rfl

theorem sig_logit {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : sig (Real.log (w / (1 - w))) = w :=
  sig_log' h0 h1

theorem stop_change {x y : ℝ → ℂ} {z : ℂ} {a b : ℝ} {G H : ℝ → ℝ} (hx : Ridge x z)
    (hy : Ridge y z) (A : Change x y a b G H) {s : ℝ} (hs : s ≤ a) :
    Curve.ofRaw (stop hx s) = Curve.ofRaw (stop hy (G s)) := by
  set sa := sig s with hsa
  set sb := sig (G s) with hsb
  have a0s : 0 < sa := sig_pos s
  have a1s : sa < 1 := sig_lt_one s
  have b0s : 0 < sb := sig_pos _
  have b1s : sb < 1 := sig_lt_one _
  set r : ℝ → ℝ := fun v => Real.log (sa * v / (1 - sa * v)) with hr
  have hsr : ∀ v : I, 0 < (v : ℝ) → sig (r v) = sa * v ∧ r v ≤ s := fun v hv => by
    have h1 : sa * v ≤ sa := mul_le_of_le_one_right a0s.le v.2.2
    have h2 := sig_logit (mul_pos a0s hv) (h1.trans_lt a1s)
    refine ⟨h2, sig_strictMono.le_iff_le.1 ?_⟩
    show sig (r v) ≤ sig s
    rw [show sig (r v) = sa * v from h2]
    exact h1
  set φ : ℝ → ℝ := fun v => if v ≤ 0 then 0 else sig (G (r v)) / sb with hφ
  have hφp : ∀ v : ℝ, 0 < v → φ v = sig (G (r v)) / sb := fun v hv => by
    simp only [hφ]
    exact ite_eq_right (not_le.2 hv)
  have hmem : ∀ v : I, φ v ∈ I := fun v => by
    rcases (show (0 : ℝ) ≤ v from v.2.1).lt_or_eq with hv | hv
    · rw [hφp _ hv]
      have h1 : G (r v) ≤ G s := A.mono.monotoneOn ((hsr v hv).2.trans hs) hs (hsr v hv).2
      exact ⟨div_nonneg (sig_pos _).le b0s.le,
        (div_le_one b0s).2 (sig_strictMono.monotone h1)⟩
    · have : φ v = 0 := by simp only [hφ, ← hv, le_refl, ite_true]
      rw [this]
      exact ⟨le_rfl, zero_le_one⟩
  set Φ : I → I := fun v => ⟨φ v, hmem v⟩ with hΦ
  have hΦm : StrictMono Φ := by
    intro v w hvw
    have hvw' : (v : ℝ) < w := hvw
    have hw : 0 < (w : ℝ) := v.2.1.trans_lt hvw'
    show φ v < φ w
    rw [hφp _ hw]
    rcases (show (0 : ℝ) ≤ v from v.2.1).lt_or_eq with hv | hv
    · rw [hφp _ hv]
      have h1 : r v < r w := by
        refine sig_strictMono.lt_iff_lt.1 ?_
        rw [(hsr v hv).1, (hsr w hw).1]
        exact mul_lt_mul_of_pos_left hvw' a0s
      have h2 : G (r v) < G (r w) :=
        A.mono ((hsr v hv).2.trans hs) ((hsr w hw).2.trans hs) h1
      exact div_lt_div_of_pos_right (sig_strictMono h2) b0s
    · have : φ v = 0 := by simp only [hφ, ← hv, le_refl, ite_true]
      rw [this]
      exact div_pos (sig_pos _) b0s
  have hΦs : Function.Surjective Φ := by
    intro w
    rcases (show (0 : ℝ) ≤ w from w.2.1).lt_or_eq with hw | hw
    swap
    · refine ⟨0, Subtype.ext ?_⟩
      show φ 0 = w
      simp only [hφ, le_refl, if_true, hw]
    have h1 : sb * w ≤ sb := mul_le_of_le_one_right b0s.le w.2.2
    set q := Real.log (sb * w / (1 - sb * w)) with hq
    have hsq : sig q = sb * w := sig_logit (mul_pos b0s hw) (h1.trans_lt b1s)
    have hqs : q ≤ G s := sig_strictMono.le_iff_le.1 (by rw [hsq]; exact h1)
    have hqb : q ≤ b := hqs.trans (A.le_top hs)
    have hHs : H q ≤ s := by
      have := A.inv_mono.monotoneOn hqb (A.le_top hs) hqs
      rwa [A.left s hs] at this
    have hv0 : 0 < sig (H q) / sa := div_pos (sig_pos _) a0s
    have hv1 : sig (H q) / sa ≤ 1 := (div_le_one a0s).2 (sig_strictMono.monotone hHs)
    refine ⟨⟨sig (H q) / sa, hv0.le, hv1⟩, Subtype.ext ?_⟩
    show φ (sig (H q) / sa) = w
    have h2 : r (sig (H q) / sa) = H q := by
      refine sig_strictMono.injective ?_
      rw [(hsr ⟨_, hv0.le, hv1⟩ hv0).1]
      exact mul_div_cancel₀ _ a0s.ne'
    rw [hφp _ hv0, h2, A.right q hqb, hsq, mul_div_cancel_left₀ _ b0s.ne']
  refine ofRaw_of_orderIso (hΦm.orderIsoOfSurjective Φ hΦs) fun v => ?_
  show pathX y z (sb * φ v) = pathX x z (sa * v)
  rcases (show (0 : ℝ) ≤ v from v.2.1).lt_or_eq with hv | hv
  swap
  · have : φ v = 0 := by simp only [hφ, ← hv, le_refl, ite_true]
    rw [this, ← hv, mul_zero, mul_zero]
    simp only [pathX, le_refl, ite_true]
  have h1 : sb * φ v = sig (G (r v)) := by
    rw [hφp _ hv]
    exact mul_div_cancel₀ _ b0s.ne'
  rw [h1, ← (hsr v hv).1, pathX_sig, pathX_sig, A.pos _ ((hsr v hv).2.trans hs)]

/-! ### The two halves of the walk -/

/-- The two flow lines agree up to a time at which the first has left the closed disk. -/
def Agree (x y : ℝ → ℂ) : Prop :=
  ∃ a b G H, Change x y a b G H ∧ x a ∉ Metric.closedBall (0 : ℂ) 3

theorem start_crv {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) : (crv x z).start = pt z := run_zero h

theorem joinPath_eq {x y : ℝ → ℂ} {u v : ℂ} {s t : ℝ} (hx : Ridge x u) (hy : Ridge y v)
    (huv : u ≠ v) (h : Mat x y s t) (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t') :
    (crv x u).joinPath (crv y v) =
      ((crv x u).part 0 (ck hx s)).join ((crv y v).part 0 (ck hy t)).rev := by
  have h1 : (crv x u).start ≠ (crv y v).start := by
    rw [start_crv hx, start_crv hy]
    exact fun hh => huv (OnePoint.coe_injective hh)
  unfold Curve.joinPath
  rw [ite_eq_right h1, (isLeast_merger hx hy h hl).2]

theorem meet_parts {x y : ℝ → ℂ} {u v : ℂ} {s t : ℝ} (hx : Ridge x u) (hy : Ridge y v)
    (h : Mat x y s t) :
    ((crv x u).part 0 (ck hx s)).finish = ((crv y v).part 0 (ck hy t)).rev.start := by
  rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, run_ck, run_ck, mat_eq h]

theorem ends_join {x y : ℝ → ℂ} {u v : ℂ} {s t : ℝ} (hx : Ridge x u) (hy : Ridge y v)
    (h : Mat x y s t) :
    (((crv x u).part 0 (ck hx s)).join ((crv y v).part 0 (ck hy t)).rev).start = pt u ∧
    (((crv x u).part 0 (ck hx s)).join ((crv y v).part 0 (ck hy t)).rev).finish = pt v := by
  constructor
  · rw [N31_6.start_join (meet_parts hx hy h), N31_6.start_part, run_zero hx]
  · rw [N31_6.finish_join (meet_parts hx hy h), N31_6.finish_rev, N31_6.start_part, run_zero hy]

theorem before_exit {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) {s a : ℝ}
    (ha : x a ∉ Metric.closedBall (0 : ℂ) 3)
    (ht : ((crv x u).part 0 (ck hx s)).trace ⊆ pt '' Metric.closedBall (0 : ℂ) 3) : s < a := by
  refine lt_of_not_ge fun h => ha ?_
  have h1 : pt (x a) ∈ ((crv x u).part 0 (ck hx s)).trace := by
    rw [IGBlueprint.Lib.N31_2Fin.crv_part_eq]
    exact mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ h))
  obtain ⟨w, hw, e⟩ := ht h1
  rwa [OnePoint.coe_injective e] at hw

/-- **The first half of the walk is local.** -/
theorem joinPath_local {x y x' y' : ℝ → ℂ} {u v : ℂ} {s t : ℝ} (hx : Ridge x u)
    (hy : Ridge y v) (hx' : Ridge x' u) (hy' : Ridge y' v) (huv : u ≠ v)
    (hcr : ∀ p q, x p = y q → CR x y p q) (hcr' : ∀ p q, x' p = y' q → CR x' y' p q)
    (h : Mat x y s t) (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t')
    (hex : ∃ s' t', Mat x' y' s' t' ∧ ∀ p q, Mat x' y' p q → s' ≤ p ∧ t' ≤ q)
    (A : Agree x x') (B : Agree y y')
    (htr : ((crv x u).joinPath (crv y v)).trace ⊆ pt '' Metric.closedBall (0 : ℂ) 3) :
    (crv x u).joinPath (crv y v) = (crv x' u).joinPath (crv y' v) := by
  obtain ⟨a, b, G, H, A, ha⟩ := A
  obtain ⟨c, d, G₂, H₂, B, hc⟩ := B
  rw [joinPath_eq hx hy huv h hl, N7_3Fin.trace_join (meet_parts hx hy h), trace_rev] at htr
  have hs := before_exit hx ha (subset_union_left.trans htr)
  have ht := before_exit hy hc (subset_union_right.trans htr)
  obtain ⟨h1, h2⟩ := least_change hx hy hx' hy' hcr hcr' A B h hl hs ht hex
  rw [joinPath_eq hx hy huv h hl, joinPath_eq hx' hy' huv h1 h2, part_crv, part_crv,
    part_crv, part_crv, stop_change hx hx' A hs.le, stop_change hy hy' B ht.le]

theorem joinPath_swap {x y : ℝ → ℂ} {u v : ℂ} {s t : ℝ} (hx : Ridge x u) (hy : Ridge y v)
    (huv : u ≠ v) (h : Mat x y s t) (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t') :
    (crv y v).joinPath (crv x u) = ((crv x u).joinPath (crv y v)).rev := by
  have hl' : ∀ t' s', Mat y x t' s' → t ≤ t' ∧ s ≤ s' := fun t' s' hh =>
    (hl s' t' (mat_symm hh)).symm
  rw [joinPath_eq hy hx huv.symm (mat_symm h) hl', joinPath_eq hx hy huv h hl,
    rev_join (meet_parts hx hy h), rev_rev]

/-! ### The walk in a world -/

variable {k : ℝ} {e e' f f' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ}

theorem half_ends (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ((cv e u).joinPath (cv e v)).start = pt u ∧ ((cv e u).joinPath (cv e v)).finish = pt v := by
  obtain ⟨s, t, h, hl⟩ := least W hu hv huv
  unfold cv
  rw [joinPath_eq (W.ridge hu) (W.ridge hv) huv h hl]
  exact ends_join (W.ridge hu) (W.ridge hv) h

theorem half_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (cv e v).joinPath (cv e u) = ((cv e u).joinPath (cv e v)).rev := by
  obtain ⟨s, t, h, hl⟩ := least W hu hv huv
  exact joinPath_swap (W.ridge hu) (W.ridge hv) huv h hl

theorem half_local (W : World k e e' S) (V : World k f f' S) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (A : Agree (pth e u) (pth f u)) (B : Agree (pth e v) (pth f v))
    (htr : ((cv e u).joinPath (cv e v)).trace ⊆ pt '' Metric.closedBall (0 : ℂ) 3) :
    (cv e u).joinPath (cv e v) = (cv f u).joinPath (cv f v) := by
  obtain ⟨s, t, h, hl⟩ := least W hu hv huv
  exact joinPath_local (W.ridge hu) (W.ridge hv) (V.ridge hu) (V.ridge hv) huv
    (W.cL u hu v hv) (V.cL u hu v hv) h hl (least V hu hv huv) A B htr

theorem halves_meet (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ((cv e u).joinPath (cv e v)).finish = ((cv e' v).joinPath (cv e' u)).start ∧
    ((cv e' v).joinPath (cv e' u)).finish = ((cv e u).joinPath (cv e v)).start := by
  have h1 := half_ends W hu hv huv
  have h2 := half_ends W.sw hv hu huv.symm
  exact ⟨h1.2.trans h2.1.symm, h2.2.trans h1.1.symm⟩

/-- **The walk is local**: two worlds whose flow lines agree until they leave the disk have the
same walk, if the walk of the first stays in the disk. -/
theorem wlk_local (W : World k e e' S) (V : World k f f' S) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (A : Agree (pth e u) (pth f u)) (B : Agree (pth e v) (pth f v))
    (A' : Agree (pth e' u) (pth f' u)) (B' : Agree (pth e' v) (pth f' v))
    (htr : (wlk e e' u v).trace ⊆ pt '' Metric.closedBall (0 : ℂ) 3) :
    wlk e e' u v = wlk f f' u v := by
  unfold wlk at htr ⊢
  rw [N7_3Fin.trace_join (halves_meet W hu hv huv).1] at htr
  rw [half_local W V hu hv huv A B (subset_union_left.trans htr),
    half_local W.sw V.sw hv hu huv.symm B' A' (subset_union_right.trans htr)]

/-- **Exchanging the seeds** keeps the points of the walk and those it winds around. -/
theorem inside_wlk_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    inside (wlk e e' v u) = inside (wlk e e' u v) := by
  have h := halves_meet W hu hv huv
  unfold wlk
  rw [half_swap W hu hv huv, half_swap W.sw hv hu huv.symm, ← rev_join h.2, inside_rev]
  exact inside_swap h.2 h.1

/-! ### Exit times -/

theorem exit_facts {e : PlaneRay} {u : ℂ} (h : Ridge (pos e u) u) (hu : ‖u‖ < 3) :
    pos e u (e.exitTime (win (Metric.ball (-u) (7 / 2)))) ∉ Metric.closedBall (0 : ℂ) 3 := by
  set V := win (Metric.ball (-u) (7 / 2)) with hV
  have hp : points V = Metric.ball (-u) (7 / 2) := Metric.isOpen_ball.interior_eq
  have hη : e.η = fun s => pos e u s - u := by
    funext s
    simp [pos]
  have hc : Continuous e.η := by
    rw [hη]
    exact h.cont.sub continuous_const
  have hmem : ∀ s, e.η s ∈ points V ↔ pos e u s ∈ Metric.ball (0 : ℂ) (7 / 2) := fun s => by
    rw [hp, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_zero_right, sub_neg_eq_add]
    rfl
  set T := {s : ℝ | e.η s ∉ points V} with hT
  have hne : T.Nonempty := by
    have h1 : ∀ᶠ s in atTop, pos e u s ∉ Metric.closedBall (0 : ℂ) (7 / 2) :=
      h.top (Metric.isBounded_closedBall.compl)
    obtain ⟨s, hs⟩ := h1.exists
    exact ⟨s, fun hh => hs (Metric.ball_subset_closedBall ((hmem s).1 hh))⟩
  have hcl : IsClosed T := by
    have : IsOpen (points V) := by
      rw [hp]
      exact Metric.isOpen_ball
    exact (this.preimage hc).isClosed_compl
  have hbdd : BddBelow T := by
    have h1 : ∀ᶠ s in atBot, pos e u s ∈ Metric.ball (0 : ℂ) (7 / 2) :=
      h.bot (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        linarith))
    obtain ⟨N, hN⟩ := eventually_atBot.1 h1
    exact ⟨N, fun s hs => le_of_not_gt fun hh => hs ((hmem s).2 (hN s hh.le))⟩
  have h2 : e.exitTime V ∈ T := hcl.csInf_mem hne hbdd
  intro hh
  refine h2 ((hmem _).2 ?_)
  rw [Metric.mem_closedBall] at hh
  rw [Metric.mem_ball]
  linarith

/-- Two flow lines from the same seed with the same exit piece agree until they leave. -/
theorem agree_of_exit {e f : PlaneRay} {u : ℂ} (he : Nice e) (hf : Nice f) (hu : ‖u‖ < 3)
    (h : e.exitPath (win (Metric.ball (-u) (7 / 2))) =
      f.exitPath (win (Metric.ball (-u) (7 / 2)))) : Agree (pos e u) (pos f u) := by
  set V := win (Metric.ball (-u) (7 / 2)) with hV
  have harc : ∀ {e : PlaneRay}, Nice e → ∀ s, N28_2Fin.LocArc e.η s := fun {e} he s => by
    have h1 := (he.ridge 0).arc s
    have h2 : pos e 0 = e.η := by
      funext s
      simp [pos]
    rwa [h2] at h1
  obtain ⟨g, hg⟩ := iso_of_prefix (he.full.can.2 (e.exitTime V)).1
    (hf.full.can.2 (f.exitTime V)).1 (fun s _ => harc he s) (fun s _ => harc hf s) h
  have hg' : ∀ r : Iic (e.exitTime V), pos f u (g r) = pos e u r := fun r => by
    show f.η (g r) + u = e.η r + u
    rw [hg r]
  obtain ⟨G, H, A⟩ := change_of_iso g hg'
  exact ⟨_, _, G, H, A, exit_facts (he.ridge u) hu⟩

end MoT.Pf.S23_P3b
