import imbrie.QRD3PGen
import imbrie.QPD3Ros
import imbrie.QPS6eLgRF3
import imbrie.QUZjClose
import imbrie.QPRun
import imbrie.I1WRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QUZp1Out
import imbrie.QUZfDefs
import imbrie.QULtIv

/-! # QRD3PCls · the metadata of the filtered class run: `RegF`, `BareF`, `PassMeta`

Log `imbrie/QR_D3P_log.md`. Generic in the legal-run hypothesis and an admissible history `H` (any
`Q`, sample, mask, skeleton zero-filter): `regF_cls`, `bareF_cls`, `passMeta_cls`. The register facts are
`QPD3.reg_res` / `cellsC_res` / `gcell_res` (unconditional), the roster facts come from `Book` of the formal run
through the roster identity (`QPS6eLgR.facts_complCF`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD3P

open MBL ImbrieModel PX PX.PW PX.FH PX.FC QPRun I1WRun QPConstEx QXFinal3 QPT2Cat QUZ
open QULt (Z2)

variable {L : ℕ}

/-- **`PassMeta` at the cellular interior of any zone** from `RegF`, `Book` (the roster's bookings: QUZi's
`passMeta_of` reads only `ordBk` and `posBk` of `GF.RosterSt`, which `Book` gives), `BareF` and `0 < L`. -/
theorem passMeta_of_book {x : WSt L} (hr : RegF x) (hb : I1RPShell.Book x.Y) (hB : BareF x.Y.st)
    (hL : 0 < L) (Z : Finset (Fin L)) : PassMeta (cellInt Z x.Y.st) x where
  reg := hr
  union := cellInt_idem Z x.Y.st
  bk := hb.ord
  pos := fun j hj => (hb.pos j hj).2
  bare := fun j src hk => ⟨(hB j src hk).2.1, (hB j src hk).2.2⟩
  table := by
    rintro j ⟨K, ρ, hk⟩
    obtain ⟨d, hd, -, hbk⟩ := hr.tabBook j K ρ hk
    by_cases hne : (x.Y.st.part.phys (x.Y.st.atom j).book).Nonempty
    · obtain ⟨y, hy⟩ := hne
      refine ⟨x.Y.st.part.cellOf y, ?_⟩
      rw [hr.stored d hd y (hbk hy)]
      exact hbk
    · refine ⟨x.Y.st.part.cellOf ⟨0, hL⟩, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Finset.empty_subset _

section Res
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **`RegF` along the filtered class run**, every clock, any skeleton zero-filter. -/
theorem regF_cls (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    RegF (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k) := by
  have h0 := QUSup.startS_fstartY_any (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid
  have hpg := (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF
  have hs := QULt.restrict_sorted hA Q
  refine QRD3P.regF_runF hfl (k + 1) h0.herm (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) rfl rfl h0.notab
    (fun k' _ => ?_) (fun k' _ => ?_) (fun k' _ => ?_) k (Nat.lt_succ_self k)
  · have e := QPD3.F_runF T F γ L ω' μ' Q (H := H) hfl k'
    have h := QPD3.reg_res T F γ L ω' μ' Q hA k'
    rw [← e] at h
    exact h
  · have e := QPD3.F_runF T F γ L ω' μ' Q (H := H) hfl (k' + 1)
    have h : (QPD3.RC T F γ L ω' μ' (FH.Hist.restrict Q H) (k' + 1)).F.cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      rw [(QPD3.kF_res T F γ L ω' μ' Q hA (k' + 1)).2]
      exact QPD3.cells_res hA Q (k' + 1)
    rw [← e] at h
    exact h
  · exact QPS6eLgR.gcell_runF hfl rfl hs hP hpg k' (QPD3.gcell_res T F γ L ω' μ' Q hA k')

/-- **`BareF` along the filtered class run**, before and after the pass. -/
theorem bareF_cls {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    BareF (QPS6eIv.R2F T F γ L ω' μ' H fl k).Y.st ∧
      BareF (wPassC T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' H fl k)).st := by
  have h0 := QUSup.startS_fstartY_any (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)
  exact bareF_runF hfl (fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩) k

end Res

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **`PassMeta` of the filtered class run at `F3`** at the cellular interior of any zone (`0 < L`). -/
theorem passMeta_cls (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (hL0 : 0 < L) (k : ℕ) (Z : Finset (Fin L)) :
    PassMeta (cellInt Z (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st)
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k) :=
  passMeta_of_book (regF_cls (T3 P q) (F3 P q) γ L ω' μ' Q hL hA hfl k)
    (QPS6eLgR.facts_complCF P q (L := L) (T3 P q).fp hfl hL hA Q ω' μ' k).1
    (bareF_cls (T3 P q) (F3 P q) γ L ω' μ' hfl k).1 hL0 Z

/-- **Lemma N on any state with the roster of the unfiltered completed class run** (`F3`): a selected record
spans at most `348 a_{k+1}` sites (port of `QUZi.recD_fZL_F3`, with `QPD3.runM_res` for the completed run's
roster, partition and register in place of the witness's). -/
theorem recD_of_rIso (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ) {Y : GState L}
    (e : I1QRel.RIso Y (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y) :
    ∀ i ∈ Weak.sel (wpar (T3 P q) (F3 P q) γ ω').P Y.st,
    ∀ a ∈ Y.st.part.phys (Y.st.ord.entry i).book, ∀ b ∈ Y.st.part.phys (Y.st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (k + 1) := by
  intro i' hi' a ha b hb
  have hM := QPD3.runM_res (T3 P q) (F3 P q) γ L ω' μ' Q hL hA k
  set i := e.eo i' with hidef
  rw [← I1RLDefs.rOrdBook e i'] at ha hb
  have hgr : ((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade =
      (Y.st.ord.entry i').grade := (I1QRel.RIso.ord_meta e i').1
  have hkk : (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.k = Y.st.k :=
    I1QRel.RIso.k_eq e
  have hk1 : (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.k = k + 1 := hM.k
  have hWF : PP.WFReg (F3 P q).par k
      (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).F := by
    have hF : (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).F =
        I1Geom.fReg (F3 P q).par (FH.Hist.restrict Q H) k := hM.F
    rw [hF]
    exact QUSw.wfReg_restrict (I1HistAdm.adm_of_FH hA).1 Q k
  obtain ⟨hs1, hs2⟩ := WeakA.mem_selSet_of_mem_sel _ hi'
  rw [← hkk, hk1, ← hgr] at hs1 hs2
  have hlo : (F3 P q).par.a (k + 1) ≤
      ((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade := by
    have e1 : ((F3 P q).Pr γ ω').a (k + 1) = (F3 P q).par.a (k + 1) := hL.sched.a (k + 1)
    exact e1 ▸ hs1
  have hhi : ((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade <
      aT (k + 2) := by
    have e2 : ((F3 P q).Pr γ ω').b (k + 1) = (F3 P q).par.a (k + 2) := hL.sched.a (k + 2)
    have hs2' : ((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade <
        ((F3 P q).Pr γ ω').b (k + 1) := hs2
    rw [e2] at hs2'
    exact hs2'
  have hd := QUZi.book_diam hWF hM.pcoh (8844 / 51) (QUZi.cph_F3 P q).le _ (hM.roster.st.ordBk i) _ hlo
    (hL.sched.s ▸ hM.roster.st.ordJ3 i) a ha b hb
  have h9 : 5 * aT (k + 2) ≤ 9 * aT (k + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade : ℝ)
      + 1 ≤ aT (k + 2) := by exact_mod_cast hhi
  have h9R : 5 * (aT (k + 2) : ℝ) ≤ 9 * aT (k + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤
      ((QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ aT (k + 1) := Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 348 * aT (k + 1) := by nlinarith
  exact_mod_cast hR

/-- **The cells of the completed class run at clock `k` span at most `cellB k` sites** (stored cells are
guards of records of the admissible history, (A5); free cells are single sites; no stored cell at clock `0`). -/
theorem cellD_RC (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ) :
    ∀ c, ∀ a ∈ (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.part.cell c,
      ∀ b ∈ (QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.part.cell c,
        b.val ≤ a.val + QUZi.cellB (F3 P q) k := by
  have hpc := QPD3.pcoh_res (T3 P q) (F3 P q) γ L ω' μ' Q hA k
  by_cases h0 : k = 0
  · subst h0
    refine QUZi.cellD_of_pcoh hpc fun d hd => ?_
    exact absurd hd (by simp [FC.wRunC, wStart, I1OpStep.cc, I1Geom.reg0])
  · have e1 : QUZi.cellB (F3 P q) k = QUGSep.gk (F3 P q).par k := by
      unfold QUZi.cellB
      simp only [h0, ↓reduceIte]
    rw [e1]
    refine QUZi.cellD_of_pcoh hpc fun d hd => ?_
    have hF := (QPD3.kF_res (T3 P q) (F3 P q) γ L ω' μ' Q hA k).2
    have hd' : d ∈ (PX.FH.fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (FH.Hist.restrict Q H) k).cells := by
      have e2 : (I1Geom.fReg (F3 P q).par (FH.Hist.restrict Q H) k).cells =
          (PX.FH.fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (FH.Hist.restrict Q H) k).cells := by
        rw [I1Geom.fReg_eq_toReg]
        rfl
      rw [← e2, ← hF]
      exact hd
    exact (QULt.cellLen_cls hA (I1HistAdm.ofReg_mono _) Q k d hd').trans (Nat.le_succ _)

/-- **`BareF` along the class formal run**, every clock (port of `QUZi.bareF_fZL`). -/
theorem bareF_Z2 (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    BareF (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st := by
  induction k with
  | zero =>
    have h0 := QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ ω').P ((F3 P q).n γ) μ' ω' 0 L
      ((F3 P q).plus L)
    exact fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩
  | succ k ih =>
    show BareF (QPLR.fZ (wpar (T3 P q) (F3 P q) γ ω') ((F3 P q).D L)
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ ω').P ((F3 P q).n γ) μ' ω' 0 L ((F3 P q).plus L))
      I1Geom.reg0 (FH.Hist.restrict Q H) (k + 1)).st
    rw [QULe.fZ_succ_st (par := (T3 P q).fp) (ω := ω') (o := 0) rfl (QULt.restrict_sorted hA Q) k]
    exact bareF_step _ _ _ (bareF_gpassF _ ih)

/-- **Tables of the class formal state lie in one cell** (`0 < L`; through the roster identity with the
completed run, whose `PassMeta` is `passMeta_cls` at the identity filter; port of `QUZi.table_fZL`). -/
theorem table_Z2 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (hL0 : 0 < L) (k : ℕ) :
    ∀ j', ((Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.atom j').IsTable →
      ∃ c, (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.part.phys
        ((Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.atom j').book ⊆
        (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.part.cell c := by
  intro j' hj'
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T3 P q) hL hA Q (L := L) ω' μ' k).1
  obtain ⟨j0, rfl⟩ := e'.ea.surjective j'
  have hm := I1RLDefs.rAtomMeta e' j0
  have hpm := passMeta_cls P q hL hA Q ω' μ' (fl := fun _ => id) QPS6eRun.zeroFilter_id hL0 k Finset.univ
  have hid : QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) (fun _ => id) k =
      QPD3.RC (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k := QPS6eLgR.runF_id_eq k
  rw [hid] at hpm
  have ht0 := QUZi.isTable_of_eraseρ hm.1 hj'
  obtain ⟨c, hc⟩ := hpm.table j0 ht0
  rw [hm.2]
  exact QUZi.cell_congr (I1QRel.RIso.part_eq e').symm ⟨c, hc⟩

/-- **`FormalMeta` of the class formal state at the cellular interior of any zone** (`ClockF.fm`). -/
theorem formalMeta_Z2 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (hL0 : 0 < L) (k : ℕ) (Z : Finset (Fin L)) :
    FormalMeta (cellInt Z (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st)
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  have hM := (QULt.minv_runC hL hA Q ω' μ' L k).1
  exact ⟨cellInt_idem _ _, hM.book.ord, fun j' hj => (hM.book.pos j' hj).2,
    bareF_Z2 P q hA Q ω' μ' k, table_Z2 P q hL hA Q ω' μ' hL0 k⟩

/-- **The pass zone of the filtered class run** (`ClockZF.pass`): from the families' clauses `FamZ`
(atoms `617 a_{k+1}`, cells `cellB`, selected records `348 a_{k+1}`, overhang `833 a_{k+1}`). -/
theorem passZ_cls (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) {K Km : ℕ → Finset (Fin L)}
    (hf : QUZi.FamZ K Km (fun k => 617 * aT (k + 1)) (QUZi.cellB (F3 P q)) (fun k => 348 * aT (k + 1))
      (QUGSep.gk (F3 P q).par) (fun k => 833 * aT (k + 1))) (k : ℕ) :
    Km k ⊆ zonePassR (wpar (T3 P q) (F3 P q) γ ω').P
      (cellInt (K k) (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st)
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y := by
  obtain ⟨e⟩ := QPD3.eY_runF (T3 P q) (F3 P q) γ L ω' μ' Q hL hA hfl k
  exact box_sub_zonePassR _ (QPS6eRun.allDiam_complCF P q (T3 P q).fp hfl hL hA Q ω' μ' k)
    (QUZi.cellD_congr (I1QRel.RIso.part_eq e) (cellD_RC (L := L) P q hA Q ω' μ' k))
    (recD_of_rIso P q hL hA Q ω' μ' k e) (hf.hR1 k) (hf.hR2 k) (hf.reach k)

/-- **The pass zone of the class formal run** (`ClockF.pass`), same inputs. -/
theorem passF_cls (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {K Km : ℕ → Finset (Fin L)}
    (hf : QUZi.FamZ K Km (fun k => 617 * aT (k + 1)) (QUZi.cellB (F3 P q)) (fun k => 348 * aT (k + 1))
      (QUGSep.gk (F3 P q).par) (fun k => 833 * aT (k + 1))) (k : ℕ) :
    Km k ⊆ zonePassR (wpar (T3 P q) (F3 P q) γ ω').P
      (cellInt (K k) (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st)
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  obtain ⟨e⟩ := (QULt.sameRoster2 (T := T3 P q) hL hA Q (L := L) ω' μ' k).1
  exact box_sub_zonePassR _ (QULt.allDiam_formalC (L := L) P q hL hA Q ω' μ' k)
    (QUZi.cellD_congr (I1QRel.RIso.part_eq e).symm (cellD_RC (L := L) P q hA Q ω' μ' k))
    (recD_of_rIso P q hL hA Q ω' μ' k e.symm) (hf.hR1 k) (hf.hR2 k) (hf.reach k)

end F3

end QRD3P

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QRD3P
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH PX.FC I1WRun QPConstEx QXFinal3 QPT2Cat QUZ
open QULt (Z2)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
/-- Generic sibling at `F3g Crec` of `passMeta_cls`. -/
theorem passMeta_clsg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (hL0 : 0 < L) (k : ℕ) (Z : Finset (Fin L)) :
    PassMeta (cellInt Z (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st)
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k) :=
  passMeta_of_book (regF_cls (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL hA hfl k)
    (QPS6eLgR.facts_complCFg P q (L := L) (T3g Crec P q).fp hfl hL hA Q ω' μ' k).1
    (bareF_cls (T3g Crec P q) (F3g Crec P q) γ L ω' μ' hfl k).1 hL0 Z

/-- Generic sibling at `F3g Crec` of `recD_of_rIso`. -/
theorem recD_of_rIsog (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ) {Y : GState L}
    (e : I1QRel.RIso Y (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y) :
    ∀ i ∈ Weak.sel (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P Y.st,
    ∀ a ∈ Y.st.part.phys (Y.st.ord.entry i).book, ∀ b ∈ Y.st.part.phys (Y.st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (k + 1) := by
  intro i' hi' a ha b hb
  have hM := QPD3.runM_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL hA k
  set i := e.eo i' with hidef
  rw [← I1RLDefs.rOrdBook e i'] at ha hb
  have hgr : ((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade =
      (Y.st.ord.entry i').grade := (I1QRel.RIso.ord_meta e i').1
  have hkk : (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.k = Y.st.k :=
    I1QRel.RIso.k_eq e
  have hk1 : (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.k = k + 1 := hM.k
  have hWF : PP.WFReg (F3g Crec P q).par k
      (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).F := by
    have hF : (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).F =
        I1Geom.fReg (F3g Crec P q).par (FH.Hist.restrict Q H) k := hM.F
    rw [hF]
    exact QUSw.wfReg_restrict (I1HistAdm.adm_of_FH hA).1 Q k
  obtain ⟨hs1, hs2⟩ := WeakA.mem_selSet_of_mem_sel _ hi'
  rw [← hkk, hk1, ← hgr] at hs1 hs2
  have hlo : (F3g Crec P q).par.a (k + 1) ≤
      ((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade := by
    have e1 : ((F3g Crec P q).Pr γ ω').a (k + 1) = (F3g Crec P q).par.a (k + 1) := hL.sched.a (k + 1)
    exact e1 ▸ hs1
  have hhi : ((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade <
      aT (k + 2) := by
    have e2 : ((F3g Crec P q).Pr γ ω').b (k + 1) = (F3g Crec P q).par.a (k + 2) := hL.sched.a (k + 2)
    have hs2' : ((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade <
        ((F3g Crec P q).Pr γ ω').b (k + 1) := hs2
    rw [e2] at hs2'
    exact hs2'
  have hd := QUZi.book_diam hWF hM.pcoh (8844 / 51) (QUZi.cph_F3g P q).le _ (hM.roster.st.ordBk i) _ hlo
    (hL.sched.s ▸ hM.roster.st.ordJ3 i) a ha b hb
  have h9 : 5 * aT (k + 2) ≤ 9 * aT (k + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade : ℝ)
      + 1 ≤ aT (k + 2) := by exact_mod_cast hhi
  have h9R : 5 * (aT (k + 2) : ℝ) ≤ 9 * aT (k + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤
      ((QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ aT (k + 1) := Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 348 * aT (k + 1) := by nlinarith
  exact_mod_cast hR

set_option linter.unusedSectionVars false in
/-- Generic sibling at `F3g Crec` of `cellD_RC`. -/
theorem cellD_RCg (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ) :
    ∀ c, ∀ a ∈ (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.part.cell c,
      ∀ b ∈ (QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.part.cell c,
        b.val ≤ a.val + QUZi.cellB (F3g Crec P q) k := by
  have hpc := QPD3.pcoh_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA k
  by_cases h0 : k = 0
  · subst h0
    refine QUZi.cellD_of_pcoh hpc fun d hd => ?_
    exact absurd hd (by simp [FC.wRunC, wStart, I1OpStep.cc, I1Geom.reg0])
  · have e1 : QUZi.cellB (F3g Crec P q) k = QUGSep.gk (F3g Crec P q).par k := by
      unfold QUZi.cellB
      simp only [h0, ↓reduceIte]
    rw [e1]
    refine QUZi.cellD_of_pcoh hpc fun d hd => ?_
    have hF := (QPD3.kF_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA k).2
    have hd' : d ∈ (PX.FH.fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (FH.Hist.restrict Q H) k).cells := by
      have e2 : (I1Geom.fReg (F3g Crec P q).par (FH.Hist.restrict Q H) k).cells =
          (PX.FH.fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (FH.Hist.restrict Q H) k).cells := by
        rw [I1Geom.fReg_eq_toReg]
        rfl
      rw [← e2, ← hF]
      exact hd
    exact (QULt.cellLen_cls hA (I1HistAdm.ofReg_mono _) Q k d hd').trans (Nat.le_succ _)

set_option linter.unusedSectionVars false in
/-- Generic sibling at `F3g Crec` of `bareF_Z2`. -/
theorem bareF_Z2g (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    BareF (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st := by
  induction k with
  | zero =>
    have h0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L
      ((F3g Crec P q).plus L)
    exact fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩
  | succ k ih =>
    show BareF (QPLR.fZ (wpar (T3g Crec P q) (F3g Crec P q) γ ω') ((F3g Crec P q).D L)
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 (FH.Hist.restrict Q H) (k + 1)).st
    rw [QULe.fZ_succ_st (par := (T3g Crec P q).fp) (ω := ω') (o := 0) rfl (QULt.restrict_sorted hA Q) k]
    exact bareF_step _ _ _ (bareF_gpassF _ ih)

/-- Generic sibling at `F3g Crec` of `table_Z2`. -/
theorem table_Z2g (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (hL0 : 0 < L) (k : ℕ) :
    ∀ j', ((Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.atom j').IsTable →
      ∃ c, (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.part.phys
        ((Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.atom j').book ⊆
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st.part.cell c := by
  intro j' hj'
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T3g Crec P q) hL hA Q (L := L) ω' μ' k).1
  obtain ⟨j0, rfl⟩ := e'.ea.surjective j'
  have hm := I1RLDefs.rAtomMeta e' j0
  have hpm := passMeta_clsg P q hL hA Q ω' μ' (fl := fun _ => id) QPS6eRun.zeroFilter_id hL0 k Finset.univ
  have hid : QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) (fun _ => id) k =
      QPD3.RC (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k := QPS6eLgR.runF_id_eq k
  rw [hid] at hpm
  have ht0 := QUZi.isTable_of_eraseρ hm.1 hj'
  obtain ⟨c, hc⟩ := hpm.table j0 ht0
  rw [hm.2]
  exact QUZi.cell_congr (I1QRel.RIso.part_eq e').symm ⟨c, hc⟩

/-- Generic sibling at `F3g Crec` of `formalMeta_Z2`. -/
theorem formalMeta_Z2g (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (hL0 : 0 < L) (k : ℕ) (Z : Finset (Fin L)) :
    FormalMeta (cellInt Z (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  have hM := (QULt.minv_runC hL hA Q ω' μ' L k).1
  exact ⟨cellInt_idem _ _, hM.book.ord, fun j' hj => (hM.book.pos j' hj).2,
    bareF_Z2g P q hA Q ω' μ' k, table_Z2g P q hL hA Q ω' μ' hL0 k⟩

/-- Generic sibling at `F3g Crec` of `passZ_cls`. -/
theorem passZ_clsg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) {K Km : ℕ → Finset (Fin L)}
    (hf : QUZi.FamZ K Km (fun k => 617 * aT (k + 1)) (QUZi.cellB (F3g Crec P q)) (fun k => 348 * aT (k + 1))
      (QUGSep.gk (F3g Crec P q).par) (fun k => 833 * aT (k + 1))) (k : ℕ) :
    Km k ⊆ zonePassR (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (cellInt (K k) (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st)
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y := by
  obtain ⟨e⟩ := QPD3.eY_runF (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL hA hfl k
  exact box_sub_zonePassR _ (QPS6eRun.allDiam_complCFg P q (T3g Crec P q).fp hfl hL hA Q ω' μ' k)
    (QUZi.cellD_congr (I1QRel.RIso.part_eq e) (cellD_RCg (L := L) P q hA Q ω' μ' k))
    (recD_of_rIsog P q hL hA Q ω' μ' k e) (hf.hR1 k) (hf.hR2 k) (hf.reach k)

/-- Generic sibling at `F3g Crec` of `passF_cls`. -/
theorem passF_clsg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {K Km : ℕ → Finset (Fin L)}
    (hf : QUZi.FamZ K Km (fun k => 617 * aT (k + 1)) (QUZi.cellB (F3g Crec P q)) (fun k => 348 * aT (k + 1))
      (QUGSep.gk (F3g Crec P q).par) (fun k => 833 * aT (k + 1))) (k : ℕ) :
    Km k ⊆ zonePassR (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (cellInt (K k) (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k).st)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  obtain ⟨e⟩ := (QULt.sameRoster2 (T := T3g Crec P q) hL hA Q (L := L) ω' μ' k).1
  exact box_sub_zonePassR _ (QULt.allDiam_formalCg (L := L) P q hL hA Q ω' μ' k)
    (QUZi.cellD_congr (I1QRel.RIso.part_eq e).symm (cellD_RCg (L := L) P q hA Q ω' μ' k))
    (recD_of_rIsog P q hL hA Q ω' μ' k e.symm) (hf.hR1 k) (hf.hR2 k) (hf.reach k)

end F3

end QRD3P

