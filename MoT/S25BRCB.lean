import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N11_4StageChart
import MoT.Sk25Def

/-!
# Bridge for `S25BRC.n25_Fl2_beads`, part B: the timed curve of a bead

One sample.

* `exists_list`: every timed bead is an entry of a timed list of the half, so `HalfRead` speaks of it.
* `exists_path`: every block has a `BeadPath`.
* `often`: the timed curve is constant on no interval (from the clause `untimed`).
* `block_of`: one block of the untimed filling is one block (`Sec25Comp.IsBlock`) of the timed curve, with root the end of the untimed block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRC

open MoT.Sfc MoT.Sk25 MoT.Sec25Comp

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}

/-- What 19.N19.3 gives for the future half of one sample. -/
def Reads (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) : Prop :=
  ((∃ r, IsHalf γ h c a .right r) ∧
    ∀ V p, IsComp (openHalf c a) V → Sfc.IsBlock γ h (outward c a .right) V p → ∃ F b, SkB.BeadLift γ h c a .right V p F b) ∧
  ∀ r V F b, SkB.HalfLift γ h c a .right r V F b → SkB.HalfRead γ h c a .right r V b

/-- Every timed bead is an entry of a timed list. -/
theorem exists_list (H : Reads γ h c a) {b : ℝ → Sph} (hb : SkB.BeadLift γ h c a .right D p F b) :
    ∃ (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (B : ℕ → ℝ → Sph) (n : ℕ) (l : ℝ), SkB.HalfRead γ h c a .right r V B ∧ r n = some (l, p) ∧ V n = D ∧ B n = b := by
  obtain ⟨⟨⟨r, hr⟩, hL⟩, hR⟩ := H
  obtain ⟨V, G, B, hH⟩ := SkB.exists_halfLift hL hr
  obtain ⟨n, ⟨hn, hV⟩, -⟩ := hH.all D hb.comp
  obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hn
  have hsome : ∀ m, (Function.update r n (some (l, p)) m).isSome = (r m).isSome := fun m => by
    by_cases hm : m = n
    · subst hm; simp [hq]
    · simp [Function.update_of_ne hm]
  refine ⟨Function.update r n (some (l, p)), V, Function.update B n b, n, l,
    hR _ _ (Function.update G n F) _ ⟨fun m l' p' hm => ?_, fun U hU => ?_⟩, by simp, hV, by simp⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [Function.update_self] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
      rw [Function.update_self, Function.update_self]
      exact ⟨(hH.entry _ _ _ hq).1, by rw [hV]; exact hb⟩
    · rw [Function.update_of_ne hmn] at hm
      rw [Function.update_of_ne hmn, Function.update_of_ne hmn]
      exact hH.entry m l' p' hm
  · simp only [hsome]
    exact hH.all U hU

/-- The untimed curve of a bead is the timed one on the unit interval. -/
theorem fill_eq {A : Curve} {b : ℝ → Sph} {x y : ℝ} (hxy : x < y) (hb : Continuous b) (h0 : A.start = b x) (h1 : A.finish = b y)
    (hu : ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ ContinuousOn τ (Ioo 0 1) ∧ τ '' Ioo 0 1 = Ioo x y ∧ ∀ s ∈ Ioo (0 : ℝ) 1, A.run s = b (τ s)) :
    A = Curve.ofFun fun s => b (x + s * (y - x)) := by
  obtain ⟨τ, t1, -, t3, t4⟩ := hu
  have hd : 0 < y - x := sub_pos.2 hxy
  have hm : ∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ Ioo x y := fun s hs => t3 ▸ mem_image_of_mem τ hs
  let φ : ℝ → ℝ := fun s => if s ≤ 0 then 0 else if 1 ≤ s then 1 else (τ s - x) / (y - x)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hφ : ∀ s ∈ Ioo (0 : ℝ) 1, φ s = (τ s - x) / (y - x) := fun s hs => by simp [φ, not_le.2 hs.1, not_le.2 hs.2]
  have hφI : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    rw [hφ s hs]
    exact ⟨div_pos (sub_pos.2 (hm s hs).1) hd, (div_lt_one hd).2 (by linarith [(hm s hs).2])⟩
  have split : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hs.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs => by
    rcases split s hs with rfl | rfl | h
    · rw [hφ0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hφ1]; exact ⟨zero_le_one, le_rfl⟩
    · exact Ioo_subset_Icc_self (hφI s h)
  have hclk : N62_7Fin.Clk φ := by
    refine ⟨fun s hs t ht hst => ?_, hmaps, fun r hr => ?_⟩
    · rcases split s hs with rfl | rfl | h
      · rw [hφ0]; exact (hmaps ht).1
      · rw [le_antisymm ht.2 hst]
      rcases split t ht with rfl | rfl | h'
      · rw [le_antisymm hst hs.1]
      · rw [hφ1]; exact (hmaps hs).2
      · rw [hφ s h, hφ t h']
        exact div_le_div_of_nonneg_right (by linarith [t1.monotoneOn h h' hst]) hd.le
    · rcases split r hr with rfl | rfl | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hφ1⟩
      · have h2 : x + r * (y - x) ∈ Ioo x y := ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
        rw [← t3] at h2
        obtain ⟨s, hs, e⟩ := h2
        exact ⟨s, Ioo_subset_Icc_self hs, by rw [hφ s hs, e, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne']⟩
  have hc : Continuous fun s : ℝ => b (x + s * (y - x)) := hb.comp (by fun_prop)
  rw [← N62_7Fin.ofFun_run A]
  refine N62_7Fin.ofFun_reparam hc.continuousOn hclk fun s hs => ?_
  rcases split s hs with rfl | rfl | h
  · rw [hφ0, zero_mul, add_zero]; exact h0.symm
  · rw [hφ1, one_mul, add_sub_cancel]; exact h1.symm
  · rw [hφ s h, div_mul_cancel₀ _ hd.ne', add_sub_cancel, t4 s h]

/-- **Every block has the curve in quantum time.** -/
theorem exists_path (hk : 2 < γ ^ 2) (H : Reads γ h c a) (hD : IsComp (openHalf c a) D) (hB : Sfc.IsBlock γ h (outward c a .right) D p) :
    ∃ F o e β, BeadPath γ h c a D p F o e β := by
  obtain ⟨G, b, hb⟩ := H.1.2 D p hD hB
  obtain ⟨r, V, B, n, l, R, hn, rfl, rfl⟩ := exists_list H hb
  have hs : (r n).isSome := by rw [hn]; rfl
  obtain ⟨o, e, ho, hoe, ht⟩ := (R.thin hk).1 n hs
  have mo : o ∈ SkB.beadTimes c a .right (V n) := ht ▸ left_mem_Icc.2 hoe.le
  have me : e ∈ SkB.beadTimes c a .right (V n) := ht ▸ right_mem_Icc.2 hoe.le
  have vo : B n o = pt 0 := (R.opening n hs o mo).2 (ht ▸ isLeast_Icc hoe.le)
  have ve : B n e = pole := (R.closing n hs e me).2 (ht ▸ isGreatest_Icc hoe.le)
  -- the curve of the list, constant outside its interval
  set q : ℝ → Sph := fun u => B n (max o (min e u)) with hq
  have hcl : ∀ u : ℝ, max o (min e u) ∈ Icc o e := fun u => ⟨le_max_left _ _, max_le hoe.le (min_le_left _ _)⟩
  have hqc : Continuous q := (ht ▸ hb.cont).comp_continuous (by fun_prop) hcl
  have hqe : ∀ u ∈ Icc o e, q u = B n u := fun u hu => by simp only [hq, min_eq_right hu.2, max_eq_right hu.1]
  have hq0 : ∀ u ≤ o, q u = pt 0 := fun u hu => by simp only [hq]; rw [max_eq_left ((min_le_right _ _).trans hu), vo]
  have hq1 : ∀ u, e ≤ u → q u = pole := fun u hu => by simp only [hq]; rw [min_eq_left hu, max_eq_right hoe.le, ve]
  have ee : exchange ∘ exchange = id := funext N3_2.exchange_exchange
  obtain ⟨x, y, hG⟩ := hb.chart
  have gs : ∀ u ∈ Icc o e, G (B n u) = pt (c.η (a + u)) := fun u hu => by
    rw [(hb.maps u (ht ▸ hu)).2]; simp [SkB.outPath, Side.sign]
  have hfill : p.2 0 = Curve.ofFun fun s => q (o + s * (e - o)) := by
    refine fill_eq hoe hqc (by rw [hq0 o le_rfl]; exact hb.start) (by rw [hq1 e le_rfl]; exact hb.finish) ?_
    obtain ⟨τ, t1, t2, t3, t4⟩ := R.untimed n l p hn
    rw [ht, interior_Icc] at t3
    exact ⟨τ, t1, t2, t3, fun s hs => by rw [t4 s hs, hqe _ (Ioo_subset_Icc_self (t3 ▸ mem_image_of_mem τ hs))]⟩
  refine ⟨G ∘ exchange, (⟨o, ho.le⟩ : ℝ≥0), (⟨e, (ho.trans hoe).le⟩ : ℝ≥0), exchange ∘ q, ⟨?_, ht, hoe, ⟨N48_5Fin.Res.ext_exch hG.1, ?_, ?_⟩,
    N17_2Rev.continuous_exchange.comp hqc, fun u hu => ?_, fun u hu => ?_, ?_, fun u hu => ?_, ?_⟩⟩
  · rw [Function.comp_assoc, ee, Function.comp_id, ← Function.comp_assoc, ee, Function.id_comp]
    exact ⟨hb.comp, hb.chart, hb.field, hb.start, hb.finish, hb.trace, hb.block, hqc.continuousOn, fun u hu => by
      rw [hqe u (ht ▸ hu)]; exact hb.maps u hu⟩
  · show G (exchange (pt 0)) = _
    rw [N7_1C.exchange_zero, ← ve]; exact gs e (right_mem_Icc.2 hoe.le)
  · show G (exchange pole) = _
    rw [N7_1C.exchange_pole, ← vo]; exact gs o (left_mem_Icc.2 hoe.le)
  · show exchange (q u) = _
    rw [hq0 u hu, N7_1C.exchange_zero]
  · show exchange (q u) = _
    rw [hq1 u hu, N7_1C.exchange_pole]
  · have h1 : range q = closure half := by
      have h2 : range q = B n '' Icc o e := Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨_, hcl u, rfl⟩)
        (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hqe u hu⟩)
      rw [h2, ← R.full n hs, ht, insert_eq_of_mem]
      exact ⟨e, right_mem_Icc.2 hoe.le, ve⟩
    rw [range_comp, h1]
    exact Subset.antisymm N17_2Raw.mapsTo_exchange.image_subset fun z hz =>
      ⟨exchange z, N17_2Raw.mapsTo_exchange hz, N3_2.exchange_exchange z⟩
  · show G (exchange (exchange (q u))) = _
    rw [N3_2.exchange_exchange, hqe u hu]; exact gs u hu
  · have hc : Continuous fun s : ℝ => q (o + s * (e - o)) := hqc.comp (by fun_prop)
    unfold readIn turnEnds
    have hc' : Continuous fun u : ℝ => q (o + (1 - u) * (e - o)) := hqc.comp (by fun_prop)
    rw [hfill, N77_4Stubs.rev_ofFun hc.continuousOn, N5_2.map_ofFun hc'.continuousOn N17_2Rev.continuous_exchange]
    refine congrArg Curve.ofFun (funext fun s => ?_)
    show exchange (q (o + (1 - s) * (e - o))) = exchange (q (e - s * (e - o)))
    congr 2; ring

/-- **The timed curve of a bead is constant on no interval.** -/
theorem often (H : Reads γ h c a) (hb : BeadPath γ h c a D p F o e β) {u v : ℝ} (hu : (o : ℝ) ≤ u) (huv : u < v) (hv : v ≤ e) :
    ∃ w ∈ Icc u v, β w ≠ β u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, V, B, n, l, R, hn, rfl, hB⟩ := exists_list H hb.bead
  obtain ⟨τ, t1, -, t3, t4⟩ := R.untimed n l p hn
  rw [hb.times, interior_Icc] at t3
  have hne : (p.2 0).start ≠ (p.2 0).finish := by rw [hb.bead.start, hb.bead.finish]; exact OnePoint.coe_ne_infty _
  have m1 : (2 * u + v) / 3 ∈ Ioo (o : ℝ) e := ⟨by linarith, by linarith⟩
  have m2 : (u + 2 * v) / 3 ∈ Ioo (o : ℝ) e := ⟨by linarith, by linarith⟩
  rw [← t3] at m1 m2
  obtain ⟨s1, hs1, e1⟩ := m1
  obtain ⟨s2, hs2, e2⟩ := m2
  have h12 : s1 < s2 := (t1.lt_iff_lt hs1 hs2).1 (by rw [e1, e2]; linarith)
  obtain ⟨q, hq, hqn⟩ := N36_2Fin.rep_nc hne s1 (Ioo_subset_Icc_self hs1) s2 (Ioo_subset_Icc_self hs2) h12
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hs1.1.trans_le hq.1, hq.2.trans_lt hs2.2⟩
  have k1 : τ q ∈ Icc u v := ⟨by linarith [t1.monotoneOn hs1 hq' hq.1], by linarith [t1.monotoneOn hq' hs2 hq.2]⟩
  refine hqn ?_
  rw [t4 q hq', t4 s1 hs1, hB]
  show exchange (β (τ q)) = exchange (β (τ s1))
  rw [hcon _ k1, hcon (τ s1) ⟨by linarith, by linarith⟩]

/-- **One block of the untimed filling is one block in quantum time**, with the root where the untimed block ends. -/
theorem block_of (H : Reads γ h c a) (hb : BeadPath γ h c a D p F o e β) {V : Region} (hV : IsOpen V) (hs : V ⊆ half)
    (hB : (readIn p).singleBlock V) (hends : ((readIn p).inBlock V).start = ((readIn p).inBlock V).finish) :
    Sec25Comp.IsBlock β V ∧ fillRoot β V = ((readIn p).inBlock V).finish := by
  have hoe : (o : ℝ) < e := NNReal.coe_lt_coe.2 hb.lt
  have hd : (0 : ℝ) < e - o := sub_pos.2 hoe
  set A := readIn p with hA
  set L : ℝ → ℝ := fun s => e - s * (e - o) with hL
  have hLc : Continuous L := by fun_prop
  have hLI : ∀ u ∈ Icc (o : ℝ) e, ∃ s ∈ Icc (0 : ℝ) 1, L s = u := fun u hu =>
    ⟨(e - u) / (e - o), ⟨div_nonneg (by linarith [hu.2]) hd.le, (div_le_one hd).2 (by linarith [hu.1])⟩, by
      simp only [hL]; rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  have hfill : A = Curve.ofFun (β ∘ L) := hb.fill
  -- the strict clock
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (hb.cont.comp hLc).continuousOn
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, A.run (φ s) = β (L s) := fun s hs => by rw [hfill]; exact hφ.run s hs
  have hst : StrictMonoOn φ (Icc 0 1) := hφ.strict fun x y h0 hxy h1 => by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hne⟩ := often H hb (u := L y) (v := L x) (by simp only [hL]; nlinarith) (by simp only [hL]; nlinarith)
      (by simp only [hL]; nlinarith)
    obtain ⟨s, hs', rfl⟩ := hLI w ⟨le_trans (by simp only [hL]; nlinarith) hw.1, hw.2.trans (by simp only [hL]; nlinarith)⟩
    have k : ∀ {r t : ℝ}, L r ≤ L t → t ≤ r := fun {r t} h => by simp only [hL] at h; nlinarith
    exact hne ((hcon s ⟨k hw.2, k hw.1⟩).trans (hcon y ⟨hxy.le, le_rfl⟩).symm)
  obtain ⟨hσ, hσe⟩ := hφ.toClk.inv hst
  set σ := Function.invFunOn φ (Icc 0 1) with hσd
  -- from the untimed clock to the quantum time
  set G : ℝ → ℝ := L ∘ σ with hG
  have hGc : ContinuousOn G (Icc 0 1) := hLc.comp_continuousOn hσ.cont
  have hGm : AntitoneOn G (Icc 0 1) := fun x hx y hy hxy => by
    have := hσ.mono hx hy hxy
    simp only [hG, hL, Function.comp_apply]; nlinarith
  have hGr : ∀ r ∈ Icc (0 : ℝ) 1, β (G r) = A.run r := fun r hr => by
    show β (L (σ r)) = _
    rw [← hrun _ (hσ.maps hr), hσe r hr]
  obtain ⟨hne, hcl, htr⟩ := hB
  have hsub : A.inRegion V ⊆ Icc (0 : ℝ) 1 := fun _ ht => ht.1
  have hbb : BddBelow (A.inRegion V) := bddBelow_Icc.mono hsub
  have hba : BddAbove (A.inRegion V) := bddAbove_Icc.mono hsub
  have hc1 : closure (A.inRegion V) ⊆ Icc 0 1 := closure_minimal hsub isClosed_Icc
  have mi : A.firstIn V ∈ Icc (0 : ℝ) 1 := hc1 (csInf_mem_closure hne hbb)
  have ms : A.lastIn V ∈ Icc (0 : ℝ) 1 := hc1 (csSup_mem_closure hne hba)
  have hle : A.firstIn V ≤ A.lastIn V := csInf_le_csSup hne hbb hba
  have hpre : β ⁻¹' V = G '' A.inRegion V := by
    ext u
    constructor
    · intro hu
      have hu' : u ∈ Icc (o : ℝ) e := by
        refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
        · have h1 : β u ∈ V := hu
          rw [hb.before u h.le] at h1
          exact N17_2Comp.pole_not_mem_half (hs h1)
        · have h1 : β u ∈ V := hu
          rw [hb.after u h.le] at h1
          obtain ⟨z, hz, e'⟩ := hs h1
          have : z = 0 := OnePoint.coe_injective e'
          rw [this] at hz
          exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)
      obtain ⟨s, hs', rfl⟩ := hLI u hu'
      refine ⟨φ s, ⟨hφ.maps hs', by rw [hrun s hs']; exact hu⟩, ?_⟩
      show L (σ (φ s)) = L s
      rw [show σ (φ s) = s from hst.injOn.leftInvOn_invFunOn hs']
    · rintro ⟨r, hr, rfl⟩
      show β (G r) ∈ V
      rw [hGr r hr.1]; exact hr.2
  have himg : G '' Icc (A.firstIn V) (A.lastIn V) = Icc (G (A.lastIn V)) (G (A.firstIn V)) :=
    Subset.antisymm (image_subset_iff.2 fun t ht => ⟨hGm (Icc_subset_Icc mi.1 ms.2 ht) ms ht.2, hGm mi (Icc_subset_Icc mi.1 ms.2 ht) ht.1⟩)
      (intermediate_value_Icc' hle (hGc.mono (Icc_subset_Icc mi.1 ms.2)))
  have hclo : closure (β ⁻¹' V) = Icc (G (A.lastIn V)) (G (A.firstIn V)) := by
    rw [hpre, ← himg, ← hcl]
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (hGc.mono hc1).image_closure
    exact ((isCompact_Icc.of_isClosed_subset isClosed_closure hc1).image_of_continuousOn (hGc.mono hc1)).isClosed
  have hne' : (β ⁻¹' V).Nonempty := by rw [hpre]; exact hne.image _
  have hle' := hGm mi ms hle
  have hf : fillStart β V = G (A.lastIn V) :=
    ((isGLB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hclo ▸ isGLB_Icc hle')).csInf_eq hne'
  have hl : fillEnd β V = G (A.firstIn V) :=
    ((isLUB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hclo ▸ isLUB_Icc hle')).csSup_eq hne'
  have hfin : β (G (A.lastIn V)) = (A.inBlock V).finish := (hGr _ ms).trans (N1_1J.part_finish A _ _).symm
  have hsta : β (G (A.firstIn V)) = (A.inBlock V).start := (hGr _ mi).trans (N1_1J.part_start A _ _).symm
  refine ⟨⟨hne', bddBelow_Icc.mono (subset_closure.trans hclo.subset), bddAbove_Icc.mono (subset_closure.trans hclo.subset), ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : β ⁻¹' V ⊆ interior (Icc (G (A.lastIn V)) (G (A.firstIn V))) :=
      interior_maximal (subset_closure.trans hclo.subset) (hV.preimage hb.cont)
    rw [interior_Icc] at h1
    obtain ⟨u, hu⟩ := hne'
    rw [hf, hl]
    exact (h1 hu).1.trans (h1 hu).2
  · rw [hf, hl]; exact hclo
  · rw [hf, hl, ← himg, image_image, ← htr]
    unfold Curve.inBlock
    rw [N15_1.trace_part A mi.1 hle ms.2]
    exact image_congr fun r hr => hGr r (Icc_subset_Icc mi.1 ms.2 hr)
  · rw [hf, hl, hfin, hsta, hends]
  · unfold fillRoot; rw [hf, hfin]

end MoT.S25BRC
