import imbrie.QUSupClock0
import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSupClock0F · `opIn` and `one` at clock 0 on the local FORMAL state (worker QUSup)

Round of 2026-12-07 21:00 (extra worker `QUSup`). Log: `imbrie/QU_SUP_log.md` §3.

The clauses `opIn`, `one` of `QUGCdOut.FormalLoc` at clock 0: the local formal state after the formal
pass of clock 0 (`ZF0`: `I1JPass.gpassF` of the canonical start at the local mask) has the start's atoms
and the promoted records of the first pass, whose operator is the rule's split `Weak.gd = pinch`. Same
proofs as on the completed state (`QUSupClock0`): bare atoms unconditionally (`opIn0F_bare`,
`one0F_bare`), the others from `Cover0` / `One0` (`opIn0F_of_cover`, `one0F_of`). At the sample
`QPLR.wL e ω = ofBox e (sample ω)` these are the fields `opIn`, `one` of `FormalLoc … 0` verbatim. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSup

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.SB I1ZRoster I1ZSkel I1ZDefs I1YDefs
  PX.FC I1OpStep I1OpRun I1WRun
open QPRun QPT1Def QPT1Price QPRLT1
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)

variable {L : ℕ}

section Formal
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The local FORMAL state after the formal pass of clock 0, at the sample `ofBox e x` (the state of
`QUGCdOut.FormalLoc … 0` for the local run). -/
abbrev ZF0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) : GState L :=
  I1JPass.gpassF (WT F par' γ (ofBox e x)).P (QPLR.fZ (WT F par' γ (ofBox e x)) D
    (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) 0)

/-- **`opIn` at the bare atoms of the clock-0 births of the local FORMAL run**, any input, any rule. -/
theorem opIn0F_bare (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (τ : TIx L (birthsAt (decH r.1) 0)) (b : Fin L ⊕ Fin (L + 1))
    (ha : AsgAtom (ZF0 F par' γ L e r D x) (tB τ) (Sum.inl (Sum.inl b))) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((ZF0 F par' γ L e r D x).st.atom (Sum.inl (Sum.inl b))).op := by
  set Z := ZF0 F par' γ L e r D x with hZ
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

/-- **`one` at the bare atoms of the clock-0 births of the local FORMAL run**, any input, any rule: a bare atom
assigned to two clock-0 births of the local history is assigned to one (its sites lie in both guards,
which are disjoint). -/
theorem one0F_bare (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (τ τ' : TIx L (birthsAt (decH r.1) 0)) (b : Fin L ⊕ Fin (L + 1))
    (ha : AsgAtom (ZF0 F par' γ L e r D x) (tB τ) (Sum.inl (Sum.inl b)))
    (ha' : AsgAtom (ZF0 F par' γ L e r D x) (tB τ') (Sum.inl (Sum.inl b))) :
    τ = τ' := by
  set Z := ZF0 F par' γ L e r D x with hZ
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

/-- **`opIn` at the positive atoms of the clock-0 births of the local FORMAL run, from `Cover0`**, any rule. -/
theorem opIn0F_pos_of_cover (D : Diag L) (x : coords e → ℝ) (hC : Cover0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2)
    (τ : TIx L (birthsAt (decH r.1) 0)) (p : PosIdxY (sOutYm (F.Pr γ (ofBox e x)) (maskL e r) 0 L))
    (ha : AsgAtom (ZF0 F par' γ L e r D x) (tB τ) (Sum.inl (Sum.inr p))) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((ZF0 F par' γ L e r D x).st.atom (Sum.inl (Sum.inr p))).op := by
  set Z := ZF0 F par' γ L e r D x with hZ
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

/-- **`opIn` at every clock-0 birth of the local FORMAL run from `Cover0`**, in the exact form of the argument
`opIn` of `QUGCdOut.FormalLoc` at clock 0: bare atoms unconditionally (`opIn0F_bare`), the positive
atoms of the start and the promoted records of the first pass (operator = the pinch of the record,
`Weak.gd = pinch`) from `Cover0` and the decoupling of `QUSupDec`. Any input, any rule. -/
theorem opIn0F_of_cover (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hC : Cover0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    ∀ (τ : TIx L (birthsAt (decH r.1) 0)) (i : (ZF0 F par' γ L e r D x).st.aIdx),
      AsgAtom (ZF0 F par' γ L e r D x) (tB τ) i →
      ¬ ((ZF0 F par' γ L e r D x).st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((ZF0 F par' γ L e r D x).st.atom i).op := by
  intro τ i ha hnt
  rcases i with (b | p) | ⟨k, hk⟩
  · exact opIn0F_bare hW D x τ b ha
  · exact opIn0F_pos_of_cover D x hC ha12 τ p ha
  · set Z := ZF0 F par' γ L e r D x with hZ
    have hop : (Z.st.atom (Sum.inr ⟨k, hk⟩)).op =
        diagonal fun s => (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).value s s :=
      rfl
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
          unfold I1JPass.short at h'
          exact (Finset.mem_filter.1 h').1
        have hsel := grade_lt_of_sel (P := (F.Pr γ (ofBox e x)))
          (X := startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) rfl hk'
        have hgr : ((startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).ord.entry k).grade =
            (ordRT _ k.1).deg := rfl
        have hs' : (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).visit.len ≤
            (ordTermYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L k.1).degree := hsh
        omega
      exact (CrowdedRun.diagonal_supported hs).mono (hC τ _ hhard hv hlen hasg)

/-- **`one` at every clock-0 birth of the local FORMAL run from `One0`**, in the exact form of the argument
`one` of `QUGCdOut.FormalLoc` at clock 0: bare atoms unconditionally (`one0F_bare`), positive atoms
of the start and promoted records of the first pass from `One0`. Any input, any rule. -/
theorem one0F_of (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hO : One0 F γ L e r x)
    (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    ∀ (τ τ' : TIx L (birthsAt (decH r.1) 0)) (i : (ZF0 F par' γ L e r D x).st.aIdx),
      AsgAtom (ZF0 F par' γ L e r D x) (tB τ) i →
      AsgAtom (ZF0 F par' γ L e r D x) (tB τ') i →
      ¬ ((ZF0 F par' γ L e r D x).st.atom i).IsTable → τ = τ' := by
  intro τ τ' i ha ha' hnt
  by_contra hne
  rcases i with (b | p) | ⟨k, hk⟩
  · exact hne (one0F_bare hW D x τ τ' b ha ha')
  · have hbook : (ZF0 F par' γ L e r D x).st.part.phys ((ZF0 F par' γ L e r D x).st.atom (Sum.inl (Sum.inr p))).book = buf (posRT _ p.1).visit :=
      phys_single (L := L) _
    have h1 := (I1RLStep.asgAtom_iff (ZF0 F par' γ L e r D x) (tB τ) _).1 ha
    have h2 := (I1RLStep.asgAtom_iff (ZF0 F par' γ L e r D x) (tB τ') _).1 ha'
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
  · have hbook : (ZF0 F par' γ L e r D x).st.part.phys ((ZF0 F par' γ L e r D x).st.atom (Sum.inr ⟨k, hk⟩)).book = buf (ordRT _ k.1).visit :=
      phys_single (L := L) _
    have h1 := (I1RLStep.asgAtom_iff (ZF0 F par' γ L e r D x) (tB τ) _).1 ha
    have h2 := (I1RLStep.asgAtom_iff (ZF0 F par' γ L e r D x) (tB τ') _).1 ha'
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
        unfold I1JPass.short at h'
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

end Formal

end QUSup
