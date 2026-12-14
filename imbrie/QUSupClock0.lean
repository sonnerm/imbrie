import imbrie.QUSupDec
import imbrie.QUSupStart
import imbrie.QUGCdReg
import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSupClock0 · `opIn` at the clock-0 births of the local run (worker QUSup)

Round of 2026-12-07 21:00 (extra worker `QUSup`). Log: `imbrie/QU_SUP_log.md` §3.

The atoms of the local state after the completed pass of clock 0 (`QUGCdStmt.passD … 0`) are the start's
bare atoms, the start's live positive atoms and the promoted ordinary records of clock 0. The guards of
the clock-0 births of the local history are the WITNESS's guards, which at clock 0 are G5's hulls of `B`
and the bookings of the witness's assigned atoms ((A2) of `AdmC`, `GF.a2_of_admC`).

* `witTIx0`, `asgSitesW0_sub`: a clock-0 birth of the local history is one of the witness, and the
  witness's assigned bookings lie in its guard;
* **`bare_in_guard0`**: a bare term whose sites meet `B` has its sites inside `clip S` (the witness has
  the same bare atom with the same booking); **`opIn0_bare`**: `opIn` at every bare atom, unconditionally
  (any input, any rule);
* **`Cover0`**: the witness-side statement that remains for the other atoms: the coupled part of the
  buffer of every interval of locally hard, coupled sites, shorter than `a_2`, whose buffer meets `B`,
  lies in `clip S`. **`opIn0_pos_of_cover`**: `opIn` at every positive atom of the local start from
  `Cover0` (the local half is `QUSupDec.pos_dec`: such an atom is `0` or acts on the coupled part of the
  buffer of its visit);
* `splitT_start` (the completed split at the canonical start is the pinch), `diag_zero_of_dleaf`,
  `grade_lt_of_sel`, `ordYm_short`; **`opIn0_of_cover`**: the clause `opIn` of `QUGCdRun.ClockLoc` at
  clock 0 (exact form of `QUGCdReg2.clockLoc_of_wit`'s `hopIn` at `t = 0`) from `Cover0`, any input,
  any rule; **`one0_bare`**: the clause `one` at every bare atom of clock 0, unconditionally. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSup

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.SB I1ZRoster I1ZSkel I1ZDefs I1YDefs
  PX.FC I1OpStep I1OpRun
open QPRun QPT1Def QPT1Price QPRLT1
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)

variable {L : ℕ}

section Clock0
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The witness's state after the completed pass of clock 0. -/
abbrev Zw0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) : GState L :=
  FC.wPassC par' (WT F par' γ ω) (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
    (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H 0)

/-- **A clock-0 birth of the local history is a clock-0 birth of the witness**, with the same `B`, `S`. -/
theorem witTIx0 (hW : RowWit F par' γ L e r ω H μ j) (τ : TIx L (birthsAt (decH r.1) 0)) :
    ∃ τ' : TIx L (birthsAt H 0), tB τ' = tB τ ∧ I1VCompose.tS τ' = I1VCompose.tS τ := by
  have hm : (birthsAt (decH r.1) 0).get τ.1 ∈ birthsAt H 0 :=
    QUGCdReg.births_decH hW (List.get_mem _ _)
  obtain ⟨m, hmget⟩ := List.get_of_mem hm
  refine ⟨⟨m, ?_⟩, ?_, ?_⟩
  · show (clip L ((birthsAt H 0).get m).2.1).Nonempty
    rw [hmget]
    exact τ.2
  · show ((birthsAt H 0).get m).2.1 = ((birthsAt (decH r.1) 0).get τ.1).2.1
    rw [hmget]
  · show ((birthsAt H 0).get m).2.2 = ((birthsAt (decH r.1) 0).get τ.1).2.2
    rw [hmget]

/-- **(A2) of the witness, at the clock-0 births of the local history.** -/
theorem asgSitesW0_sub (hW : RowWit F par' γ L e r ω H μ j) (τ : TIx L (birthsAt (decH r.1) 0)) :
    asgSites (Zw0 F par' γ L ω μ H) (tB τ) ⊆ clip L (I1VCompose.tS τ) := by
  obtain ⟨τ', hB, hS⟩ := witTIx0 hW τ
  have h := GF.a2_of_admC hW.2.1 0 τ'
  rw [hB, hS] at h
  exact h

/-- **A bare term whose sites meet `B` of a clock-0 birth of the local history has its sites inside
the guard** (the witness's bare atom has the same booking, and (A2)). -/
theorem bare_in_guard0 (hW : RowWit F par' γ L e r ω H μ j) (τ : TIx L (birthsAt (decH r.1) 0))
    (b : Fin L ⊕ Fin (L + 1)) (hb : (bareSites b ∩ clip L (tB τ)).Nonempty) :
    bareSites b ⊆ clip L (I1VCompose.tS τ) := by
  refine Finset.Subset.trans ?_ (asgSitesW0_sub hW τ)
  set Z := Zw0 F par' γ L ω μ H with hZ
  let jb : Z.st.aIdx := Sum.inl (Sum.inl b)
  have hk : (Z.st.atom jb).kind = AtomKind.bare b := rfl
  have hph : Z.st.part.phys (Z.st.atom jb).book = bareSites b :=
    QULa.phys_meeting_single (bareSites b)
  have hnt : ¬ (Z.st.atom jb).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hasg : AsgAtom Z (tB τ) jb := by
    refine (I1RLStep.asgAtom_iff Z (tB τ) jb).2 ?_
    rw [QULa.aset_of_not_table hnt, hph]
    exact hb
  intro z hz
  unfold asgSites
  refine Finset.mem_biUnion.2 ⟨jb, Finset.mem_filter.2 ⟨Finset.mem_univ _, hasg, hnt⟩, ?_⟩
  rw [hph]
  exact hz

/-- **`opIn` at the bare atoms of the clock-0 births of the local run**, any input, any rule. -/
theorem opIn0_bare (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (τ : TIx L (birthsAt (decH r.1) 0)) (b : Fin L ⊕ Fin (L + 1))
    (ha : AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) (Sum.inl (Sum.inl b))) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom (Sum.inl (Sum.inl b))).op := by
  set Z := QUGCdStmt.passD F par' γ L e r D x 0 with hZ
  have hk : (Z.st.atom (Sum.inl (Sum.inl b))).kind = AtomKind.bare b := rfl
  have hph : Z.st.part.phys (Z.st.atom (Sum.inl (Sum.inl b))).book = bareSites b :=
    QULa.phys_meeting_single (bareSites b)
  have hnt : ¬ (Z.st.atom (Sum.inl (Sum.inl b))).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hb : (bareSites b ∩ clip L (tB τ)).Nonempty := by
    have := (I1RLStep.asgAtom_iff Z (tB τ) _).1 ha
    rwa [QULa.aset_of_not_table hnt, hph] at this
  have hop : (Z.st.atom (Sum.inl (Sum.inl b))).op = bareTerm (ofBox e x) 0 b := rfl
  rw [hop]
  exact (bareTerm_supported (ofBox e x) 0 b).mono (bare_in_guard0 hW τ b hb)

/-- **`one` at the bare atoms of the clock-0 births of the local run**, any input, any rule: a bare atom
assigned to two clock-0 births of the local history is assigned to one (its sites lie in both guards,
which are disjoint). -/
theorem one0_bare (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (τ τ' : TIx L (birthsAt (decH r.1) 0)) (b : Fin L ⊕ Fin (L + 1))
    (ha : AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) (Sum.inl (Sum.inl b)))
    (ha' : AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ') (Sum.inl (Sum.inl b))) :
    τ = τ' := by
  set Z := QUGCdStmt.passD F par' γ L e r D x 0 with hZ
  have hk : (Z.st.atom (Sum.inl (Sum.inl b))).kind = AtomKind.bare b := rfl
  have hph : Z.st.part.phys (Z.st.atom (Sum.inl (Sum.inl b))).book = bareSites b :=
    QULa.phys_meeting_single (bareSites b)
  have hnt : ¬ (Z.st.atom (Sum.inl (Sum.inl b))).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hb : (bareSites b ∩ clip L (tB τ)).Nonempty := by
    have := (I1RLStep.asgAtom_iff Z (tB τ) _).1 ha
    rwa [QULa.aset_of_not_table hnt, hph] at this
  have hb' : (bareSites b ∩ clip L (tB τ')).Nonempty := by
    have := (I1RLStep.asgAtom_iff Z (tB τ') _).1 ha'
    rwa [QULa.aset_of_not_table hnt, hph] at this
  by_contra hne
  have hR := QUGCdReg.reg_runLD hW D x (t := 0) (by omega)
  have h1 := bare_in_guard0 hW τ b hb
  have h2 := bare_in_guard0 hW τ' b hb'
  obtain ⟨z, hz⟩ := hb
  exact Finset.disjoint_left.1 (I1TStep.disj_S hR hne) (h1 (Finset.mem_inter.1 hz).1)
    (h2 (Finset.mem_inter.1 hz).1)

/-- **The witness-side statement at clock 0** (input of the positive atoms and of the promoted
records): for every clock-0 birth `τ` of the local history and every interval `V` of sites that are
hard in the local mask and coupled in the local sample, shorter than `a_2`, whose buffer meets `B_τ`,
the coupled part of the buffer of `V` lies in `clip S_τ`. True on paper (`QU_SUP_log.md` §3): the
witness has a live atom on the witness-hard part `V_w` of `V` (a chain word of the roster), assigned
to `B_τ` unless a soft collar site separates `B_τ` from `Q`, in which case `S_τ` misses `Q`. -/
def Cover0 (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) : Prop :=
  ∀ τ : TIx L (birthsAt (decH r.1) 0), ∀ V : Ival,
    (∀ z : Fin L, V.Mem (z.val : ℤ) → maskL e r (0 + (z.val : ℤ)) = true) →
    VisOff (L := L) (ofBox e x) 0 V → V.len < (F.Pr γ (ofBox e x)).a 2 →
    ((buf V : Finset (Fin L)) ∩ clip L (tB τ)).Nonempty →
    offBuf (ofBox e x) 0 V ⊆ clip L (I1VCompose.tS τ)

/-- **`opIn` at the positive atoms of the clock-0 births of the local run, from `Cover0`**, any rule. -/
theorem opIn0_pos_of_cover (D : Diag L) (x : coords e → ℝ) (hC : Cover0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2)
    (τ : TIx L (birthsAt (decH r.1) 0)) (p : PosIdxY (sOutYm (F.Pr γ (ofBox e x)) (maskL e r) 0 L))
    (ha : AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) (Sum.inl (Sum.inr p))) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom (Sum.inl (Sum.inr p))).op := by
  set Z := QUGCdStmt.passD F par' γ L e r D x 0 with hZ
  have hop : (Z.st.atom (Sum.inl (Sum.inr p))).op =
      (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).value := rfl
  have hbook : Z.st.part.phys (Z.st.atom (Sum.inl (Sum.inr p))).book = buf (posRT _ p.1).visit :=
    phys_single (L := L) _
  have hnt : ¬ (Z.st.atom (Sum.inl (Sum.inr p))).IsTable := by
    rintro ⟨K, ρ, hK⟩
    change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hK
    cases hK
  have hvis : (posRT _ p.1).visit = (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit :=
    (pos_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).2
  have hasg : ((buf (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit : Finset (Fin L)) ∩
      clip L (tB τ)).Nonempty := by
    have := (I1RLStep.asgAtom_iff Z (tB τ) _).1 ha
    rwa [QULa.aset_of_not_table hnt, hbook, hvis] at this
  rw [hop]
  rcases pos_dec (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1 with h0 | ⟨hv, hs⟩
  · rw [h0]
    exact IntervalAverage.supportedOn_zero _
  · have hhard : ∀ z : Fin L,
        (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit.Mem (z.val : ℤ) →
          maskL e r (0 + (z.val : ℤ)) = true := by
      intro z hz
      have hH := (QULa.yRun_hard (mask := maskL e r) (o := 0) (L := L) (PX.SB.K (F.Pr γ (ofBox e x))) (PX.SB.K (F.Pr γ (ofBox e x)))).1
        _ (List.get_mem _ p.1.1)
      rw [← hvis] at hz
      exact hH (z.val : ℤ) hz.1 hz.2
    have hlen : (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit.len < (F.Pr γ (ofBox e x)).a 2 := by
      have hsh := ((sbs_run (L := L) (F.Pr γ (ofBox e x)).χ (F.n γ) (PX.SB.K (F.Pr γ (ofBox e x))) (maskL e r) (F.Pr γ (ofBox e x)).γ (ofBox e x) 0
        (PX.SB.K (F.Pr γ (ofBox e x)))).2.1 _ (List.get_mem _
          (Fin.cast (outRelYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).diag.length.symm p.1.1))).1
      have hdeg := (Prefix.run_diagonal (F.Pr γ (ofBox e x)).χ (F.n γ) (PX.SB.K (F.Pr γ (ofBox e x))) (maskL e r) (F.Pr γ (ofBox e x)).γ (ofBox e x) 0 L
        (PX.SB.K (F.Pr γ (ofBox e x))) _ (List.get_mem _
          (Fin.cast (outRelYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).diag.length.symm p.1.1))).2
      have hK : PX.SB.K (F.Pr γ (ofBox e x)) = (F.Pr γ (ofBox e x)).a 1 - 1 := rfl
      have hs' : (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit.len ≤
          (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree := hsh
      have hd' : (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree ≤ PX.SB.K (F.Pr γ (ofBox e x)) := hdeg
      have h1 : 1 ≤ (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree :=
        (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).positive
      omega
    exact hs.mono (hC τ _ hhard hv hlen hasg)

/-! ## Promoted records of clock 0 -/

/-- **At the canonical start (empty register, gates one) the completed split is the pinch.** -/
theorem splitT_start (par : I1FRun.Params) (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) (gt : PP.Iv → ℝ × ℝ) (W : Op L) :
    I1WTRun.splitT par (startStYm P n μ ω o L plus) (cc I1Geom.reg0) gt W =
      diagonal fun s => W s s := by
  unfold I1WTRun.splitT
  have hS : ((startStYm P n μ ω o L plus).S : Op L) = 1 := by
    show ((BHComponents.gates ((Partition.single L).parts fun _ => (1 : unitaryGroup (Config L) ℂ)) :
      unitaryGroup (Config L) ℂ) : Op L) = 1
    rw [PX.gates_one]
    rfl
  rw [hS, PX.FC.phys_startStYm P n μ ω o L plus W, star_one, one_mul, mul_one]
  have hc : I1TCover.coreList (startStYm P n μ ω o L plus) (cc I1Geom.reg0) gt = [] := rfl
  rw [hc]
  ext s t
  show I1FTens.pinch (I1TCover.freeL []) W s t = _
  rw [I1FTens.pinch_apply]
  by_cases e : s = t
  · subst e
    simp
  · have hn : ¬ ∀ j ∈ I1TCover.freeL ([] : List (I1FRun.Core L)), s j = t j := by
      intro h
      apply e
      funext j
      exact h j (by simp [I1TCover.freeL])
    rw [diagonal_apply_ne _ e]
    simp only [hn, ↓reduceIte]

/-- A sector with flip `X_z` has zero diagonal. -/
theorem diag_zero_of_dleaf {ω : Disorder} {o : ℤ} {b : Bool} (x : Prefix.Term L b)
    (h : DLeaf ω o x) : (diagonal fun s => x.value s s) = 0 := by
  obtain ⟨z, -, -, hf, -⟩ := h
  have hf0 : x.flip ≠ 0 := by
    rw [hf]
    exact single_ne_zero z
  ext s t
  by_cases e : s = t
  · subst e
    simp [Prefix.Term.value, GraphRotation.op, hf0]
  · simp [diagonal_apply_ne _ e]

/-- The selected records of the first pass have grade `< a_2`. -/
theorem grade_lt_of_sel {P : Params} {X : State L} (hk : X.k = 1) {i : X.ord.idx}
    (h : i ∈ Weak.sel P X) : (X.ord.entry i).grade < P.a 2 := by
  unfold Weak.sel at h
  split_ifs at h with hf
  · have h2 := ((Set.Finite.mem_toFinset hf).1 h).2
    have e : P.b X.k = P.a 2 := by rw [hk]; rfl
    rw [e] at h2
    exact h2
  · simp at h

/-- The ordinary records of the canonical start at any mask are short (`|visit| ≤ degree`). -/
theorem ordYm_short (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (i : (ordFamYm P n μ ω o L).idx) :
    ((ordFamYm P n μ ω o L).term i).visit.len ≤ ((ordFamYm P n μ ω o L).term i).degree := by
  have R := sbs_run (L := L) P.χ n (K P) μ P.γ ω o (K P)
  rcases i with i | i
  · exact (R.1 _ (List.get_mem _ _)).1
  · exact (R.2.2 i).1

/-- **`opIn` at every clock-0 birth of the local run from `Cover0`**, in the exact form of the argument
`hopIn` of `QUGCdReg2.clockLoc_of_wit` at `t = 0`: bare atoms unconditionally (`opIn0_bare`), the positive
atoms of the start and the promoted records of the first pass (operator = the pinch of the record,
`splitT_start`) from `Cover0` and the decoupling of `QUSupDec`. Any input, any rule. -/
theorem opIn0_of_cover (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hC : Cover0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    ∀ (τ : TIx L (birthsAt (decH r.1) 0)) (i : (QUGCdStmt.passD F par' γ L e r D x 0).st.aIdx),
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) i →
      ¬ ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom i).op := by
  intro τ i ha hnt
  rcases i with (b | p) | ⟨k, hk⟩
  · exact opIn0_bare hW D x τ b ha
  · exact opIn0_pos_of_cover D x hC ha12 τ p ha
  · set Z := QUGCdStmt.passD F par' γ L e r D x 0 with hZ
    have hop : (Z.st.atom (Sum.inr ⟨k, hk⟩)).op =
        diagonal fun s => (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).value s s :=
      splitT_start par' (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 (F.plus L) _ _
    have hbook : Z.st.part.phys (Z.st.atom (Sum.inr ⟨k, hk⟩)).book = buf (ordRT _ k.1).visit :=
      phys_single (L := L) _
    have hvis : (ordRT _ k.1).visit = (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit :=
      (ord_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).2
    have hasg : ((buf (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit : Finset (Fin L)) ∩
        clip L (tB τ)).Nonempty := by
      have := (I1RLStep.asgAtom_iff Z (tB τ) _).1 ha
      rwa [QULa.aset_of_not_table hnt, hbook, hvis] at this
    rw [hop]
    rcases ord_dec (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1 with h0 | hl | ⟨hv, hs⟩
    · have hz : (diagonal fun s =>
          (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).value s s) = 0 := by
        rw [h0]
        ext s t
        by_cases e' : s = t
        · subst e'
          simp
        · simp [diagonal_apply_ne _ e']
      rw [hz]
      exact IntervalAverage.supportedOn_zero _
    · rw [diag_zero_of_dleaf _ hl]
      exact IntervalAverage.supportedOn_zero _
    · have hhard : ∀ z : Fin L,
          (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit.Mem (z.val : ℤ) →
            maskL e r (0 + (z.val : ℤ)) = true := by
        intro z hz
        have hH := QULa.ordFamR_hard
          (QULa.yRun_hard (mask := maskL e r) (o := 0) (L := L) (PX.SB.K (F.Pr γ (ofBox e x))) (PX.SB.K (F.Pr γ (ofBox e x)))) k.1.1
        rw [← hvis] at hz
        exact hH (z.val : ℤ) hz.1 hz.2
      have hlen : (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit.len < (F.Pr γ (ofBox e x)).a 2 := by
        have hsh := ordYm_short (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0
          ((ordIsoYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).e.symm k.1.1)
        have hdeg : (ordRT _ k.1).deg = (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).degree :=
          (ord_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).1
        have hk' : k ∈ Weak.sel (F.Pr γ (ofBox e x)) (startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) := by
          have h' := hk
          unfold PX.FC.short at h'
          exact (Finset.mem_filter.1 h').1
        have hsel := grade_lt_of_sel (P := (F.Pr γ (ofBox e x)))
          (X := startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) rfl hk'
        have hgr : ((startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).ord.entry k).grade =
            (ordRT _ k.1).deg := rfl
        have hs' : (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit.len ≤
            (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).degree := hsh
        omega
      exact (CrowdedRun.diagonal_supported hs).mono (hC τ _ hhard hv hlen hasg)

/-- **The witness-side statement for `one` at clock 0**: no interval of sites hard in the local mask,
shorter than `a_2`, has a buffer meeting `B` of two different clock-0 births of the local history. True on
paper (`QU_SUP_log.md` §2: the witness atom over the witness-hard part of the interval is assigned to both
births, whose guards are disjoint, or a soft site separates a box from `Q`). -/
def One0 (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) : Prop :=
  ∀ τ τ' : TIx L (birthsAt (decH r.1) 0), τ ≠ τ' → ∀ V : Ival,
    (∀ z : Fin L, V.Mem (z.val : ℤ) → maskL e r (0 + (z.val : ℤ)) = true) →
    V.len < (F.Pr γ (ofBox e x)).a 2 →
    ((buf V : Finset (Fin L)) ∩ clip L (tB τ)).Nonempty →
    ¬ ((buf V : Finset (Fin L)) ∩ clip L (tB τ')).Nonempty

/-- **`one` at every clock-0 birth of the local run from `One0`**, in the exact form of the argument
`hone` of `QUGCdReg2.clockLoc_of_wit` at `t = 0`: bare atoms unconditionally (`one0_bare`), positive atoms
of the start and promoted records of the first pass from `One0`. Any input, any rule. -/
theorem one0_of (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hO : One0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    ∀ (τ τ' : TIx L (birthsAt (decH r.1) 0)) (i : (QUGCdStmt.passD F par' γ L e r D x 0).st.aIdx),
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) i →
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ') i →
      ¬ ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom i).IsTable → τ = τ' := by
  intro τ τ' i ha ha' hnt
  by_contra hne
  rcases i with (b | p) | ⟨k, hk⟩
  · exact hne (one0_bare hW D x τ τ' b ha ha')
  · have hbook : (QUGCdStmt.passD F par' γ L e r D x 0).st.part.phys ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom (Sum.inl (Sum.inr p))).book = buf (posRT _ p.1).visit :=
      phys_single (L := L) _
    have h1 := (I1RLStep.asgAtom_iff (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) _).1 ha
    have h2 := (I1RLStep.asgAtom_iff (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ') _).1 ha'
    rw [QULa.aset_of_not_table hnt, hbook] at h1 h2
    have hvis : (posRT _ p.1).visit =
        (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit :=
      (pos_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).2
    have hhard : ∀ z : Fin L, (posRT _ p.1).visit.Mem (z.val : ℤ) →
        maskL e r (0 + (z.val : ℤ)) = true := by
      intro z hz
      have hH := (QULa.yRun_hard (mask := maskL e r) (o := 0) (L := L) (PX.SB.K (F.Pr γ (ofBox e x))) (PX.SB.K (F.Pr γ (ofBox e x)))).1
        _ (List.get_mem _ p.1.1)
      exact hH (z.val : ℤ) hz.1 hz.2
    have hlen : (posRT _ p.1).visit.len < (F.Pr γ (ofBox e x)).a 2 := by
      have hsh := ((sbs_run (L := L) (F.Pr γ (ofBox e x)).χ (F.n γ) (PX.SB.K (F.Pr γ (ofBox e x))) (maskL e r) (F.Pr γ (ofBox e x)).γ (ofBox e x) 0
        (PX.SB.K (F.Pr γ (ofBox e x)))).2.1 _ (List.get_mem _
          (Fin.cast (outRelYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).diag.length.symm p.1.1))).1
      have hdeg := (Prefix.run_diagonal (F.Pr γ (ofBox e x)).χ (F.n γ) (PX.SB.K (F.Pr γ (ofBox e x))) (maskL e r) (F.Pr γ (ofBox e x)).γ (ofBox e x) 0 L
        (PX.SB.K (F.Pr γ (ofBox e x))) _ (List.get_mem _
          (Fin.cast (outRelYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).diag.length.symm p.1.1))).2
      have hK : PX.SB.K (F.Pr γ (ofBox e x)) = (F.Pr γ (ofBox e x)).a 1 - 1 := rfl
      have hs' : (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).visit.len ≤
          (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree := hsh
      have hd' : (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree ≤ PX.SB.K (F.Pr γ (ofBox e x)) := hdeg
      have hp1 : 1 ≤ (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).degree :=
        (posTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L p.1).positive
      rw [hvis]
      omega
    exact hO τ τ' hne _ hhard hlen h1 h2
  · have hbook : (QUGCdStmt.passD F par' γ L e r D x 0).st.part.phys ((QUGCdStmt.passD F par' γ L e r D x 0).st.atom (Sum.inr ⟨k, hk⟩)).book = buf (ordRT _ k.1).visit :=
      phys_single (L := L) _
    have h1 := (I1RLStep.asgAtom_iff (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) _).1 ha
    have h2 := (I1RLStep.asgAtom_iff (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ') _).1 ha'
    rw [QULa.aset_of_not_table hnt, hbook] at h1 h2
    have hvis : (ordRT _ k.1).visit = (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit :=
      (ord_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).2
    have hhard : ∀ z : Fin L, (ordRT _ k.1).visit.Mem (z.val : ℤ) →
        maskL e r (0 + (z.val : ℤ)) = true := by
      intro z hz
      have hH := QULa.ordFamR_hard
        (QULa.yRun_hard (mask := maskL e r) (o := 0) (L := L) (PX.SB.K (F.Pr γ (ofBox e x))) (PX.SB.K (F.Pr γ (ofBox e x)))) k.1.1
      exact hH (z.val : ℤ) hz.1 hz.2
    have hlen : (ordRT _ k.1).visit.len < (F.Pr γ (ofBox e x)).a 2 := by
      have hsh := ordYm_short (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0
        ((ordIsoYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L).e.symm k.1.1)
      have hdeg : (ordRT _ k.1).deg = (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).degree :=
        (ord_metaYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).1
      have hk' : k ∈ Weak.sel (F.Pr γ (ofBox e x)) (startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) := by
        have h' := hk
        unfold PX.FC.short at h'
        exact (Finset.mem_filter.1 h').1
      have hsel := grade_lt_of_sel (P := (F.Pr γ (ofBox e x)))
        (X := startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) rfl hk'
      have hgr : ((startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).ord.entry k).grade =
          (ordRT _ k.1).deg := rfl
      have hs' : (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit.len ≤
          (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).degree := hsh
      rw [hvis]
      omega
    exact hO τ τ' hne _ hhard hlen h1 h2

end Clock0

/-! ## Consumers of the support start -/

/-- **The field `ext` at `F3 P q` from the local run's support steps alone**: QUExt's second hypothesis
`StartSoftStmt` is proved (`startSoftStmt`). -/
theorem ext_F3_of_localSteps {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hs : QUExt.LocalStepsStmt (QXFinal3.F3 P q) q.par1 γ) :
    QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  QUExt.ext_F3_of_steps hγ hs (startSoftStmt _ _ _)

/-- **`QUGCdRun.LocRunHyp` from its clock clauses alone** (its field `start` is `locRun_start`). -/
theorem locRunHyp_of_clock {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {D : Diag L} {x : coords e → ℝ}
    (h : ∀ j < jOf F.par e, QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) j) :
    QUGCdRun.LocRunHyp F par' γ L e r D x :=
  ⟨locRun_start F γ L e r x, h⟩

end QUSup
