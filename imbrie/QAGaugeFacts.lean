import imbrie.QFGeoHA
import imbrie.QRS5VPass
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1QRel
import imbrie.I1RLDefs
import imbrie.I1TCover
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRLE
import imbrie.QUZfDefs

/-! # Provider-independent data in the gauge comparison

The class and gauge histories are identical. Their entire rosters agree up to
renaming before and after the pass, including when their table modes differ.
This gives the booking clauses without using any agreement of operator values.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPT1Def

namespace QAGauge
open QPT2Cat I1RLDefs I1OpRun I1OpStep QFGeoHA I1QRel
variable {L : ℕ}

section Transport
variable {Y Y' : GState L} {V K : Finset (Fin L)}

/-- Every atom touching the smaller box lies in the larger one, in either roster. -/
theorem clos_iso (E : RIso Y Y') (h : QLShell.AllClos V K Y) : QLShell.AllClos V K Y' := by
  intro j' hj'
  obtain ⟨j, rfl⟩ := E.ea.surjective j'
  rw [(rAtomMeta E j).2] at hj'
  rw [rASupp E j]
  exact h j hj'

theorem near_iso {P : PX.Params} (E : RIso Y Y') (h : I1RPPass.NearOK P V K Y)
    (hc : QLShell.AllClos V K Y') : I1RPPass.NearOK P V K Y' := by
  refine ⟨?_, QULp.book_of_rIso E.symm h.book, fun j _ => hc j, QULp.bb_of_rIso E.symm h.bb⟩
  change (Weak.selSet P Y'.st).Finite
  rw [QRS5V.selSet_rIso P E]
  exact h.selFin.image _

theorem tabBook_iso {R : PP.Reg} (E : RIso Y Y') (ht : QUGSep.TabBook Y.st R) :
    QUGSep.TabBook Y'.st R := by
  intro j' B ρ hk
  obtain ⟨j, rfl⟩ := E.ea.surjective j'
  have h := (rAtomMeta E j).1
  rw [hk] at h
  obtain ⟨ρ', hk'⟩ : ∃ ρ', (Y.st.atom j).kind = .table B ρ' := by
    cases h0 : (Y.st.atom j).kind <;> rw [h0] at h <;> simp [I1ZDefs.eraseρ] at h
    exact ⟨_, by rw [h]⟩
  rw [(rAtomMeta E j).2]
  exact ht j B ρ' hk'

/-- A split on an entire booking reads exactly that booking. -/
theorem split_iso {w w' : I1WRun.WSt L} (E : RIso w.Y w'.Y) (hF : w'.F = w.F) (hr : QUZ.RegF w)
    (bk : Finset (Fin w'.Y.st.part.n)) :
    QRLE.splitRd w' (w'.Y.st.part.phys bk) = w'.Y.st.part.phys bk := by
  apply QRLE.splitRd_phys
  · unfold I1TAdm.StoredOK
    rw [hF, E.part_eq]
    exact hr.stored
  · rw [hF]
    exact tabBook_iso E hr.tabBook
  · rw [hF, E.part_eq]
    exact hr.gcell
  · rw [hF]
    exact hr.K3

end Transport

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ}
  {e : CD.Key} {c : T2Class} {C' θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist} {Q : PP.Iv}

theorem asg_class (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc)
    (hfp : T.fp.ϑ = T.ϑ) (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H)
    (hh : c.hist = FH.Hist.restrict Q H) (ω₀ ω : Disorder) (k : ℕ) {V : Finset (Fin L)}
    (ha : QULh.AsgMR (WT F T.fp γ ω₀).P (QRLE.zS T F γ L e c ω₀ k) (birthsAt c.hist k) V) :
    QULh.AsgMR (WT F T.fp γ ω).P (QRLE.zS T F γ L e c ω k) (birthsAt c.hist k) V := by
  have hz : ∀ ω', QRLE.zS T F γ L e c ω' k = FC.wPassC T.fp (wpar T F γ ω')
      (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k) := by
    intro ω'
    rw [QRLE.zS, QRLE.zst_mSide]
    unfold QRM11L.zD QRM11L.runD QRM11L.startD
    rw [QRLE.WT_eq_wpar T F γ ω' hfp]
  rw [hz, QRLE.WT_eq_wpar T F γ ω₀ hfp, hh] at ha
  rw [hz, QRLE.WT_eq_wpar T F γ ω hfp, hh]
  obtain ⟨e0⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω₀ (maskFn (Qu e) c) k).2
  obtain ⟨e1⟩ := QRLE.sameRoster_passZ2 (T := T) (L := L) hL (FH.Hist.restrict Q H) (maskFn (Qu e) c) ω₀ ω k
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω (maskFn (Qu e) c) k).2
  exact (QUZx.asgMR_rIsoP (P := (wpar T F γ ω₀).P) (P' := (wpar T F γ ω).P) rfl e1
    (ha.rIso e0)).rIso e2.symm

/-! ## Gate supports through a provider step -/

section Shift

section Gates
open QUZ Finset

/-- The cell gates obey both support clauses through a provider step. -/
theorem gate_step (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (rot : QUO2aRun.Trip → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) {V : Finset (Fin L)}
    (hfa : FAZ V Z.st) (hg : QUSv.GuardSepZ P Z bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hr : QUGCfStep.RotSupp rot bs V) :
    FAZ (QUSv.zoneStep V bs) (QUO2aRun.outR (QRS5.gR P Z R' bs rot) cn).st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hG := QRS5.gateDichT P Z R' bs rot hr hg.sep hcell
  intro (c' : Fin (sPart L R').n)
  change SuppZ (QUSv.zoneStep V bs) ((sPart L R').cell c')
    (((QRS5.gR P Z R' bs rot).T c' : Op L) * ((QRS5.gR P Z R' bs rot).oldGates c' : Op L))
  have hO : ∀ c0 ∈ (List.finRange Z.st.part.n).filter
      (fun c0 => decide (Z.st.part.cell c0 ⊆ (sPart L R').cell c')),
      Z.st.part.cell c0 ⊆ (sPart L R').cell c' :=
    fun c0 h0 => of_decide_eq_true (List.mem_filter.1 h0).2
  refine ⟨IntervalAverage.SupportedOn.mul' ?_ ?_, fun hc => IntervalAverage.SupportedOn.mul' ?_ ?_⟩
  · rcases hG c' with ⟨hT, -⟩ | hT
    · exact hT.mono subset_union_left
    · exact hT.mono subset_union_right
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((hfa c0).1).mono
      (Finset.union_subset_union (hO c0 hc1) (Finset.compl_subset_compl.2 hZV))
  · rw [QRS5S.T_eqP]
    split_ifs with hex
    · have hc' : sCell R' bs (Classical.choose hex) = c' := Classical.choose_spec hex
      have e := hcell (Classical.choose hex)
      rw [hc'] at e
      rw [e] at hc ⊢
      exact hr.near _ (List.get_mem _ _) (Classical.choose hex).2 (hc.trans hZV)
    · exact IntervalAverage.supportedOn_one _
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((hfa c0).2 ((hO c0 hc1).trans (hc.trans hZV))).mono (hO c0 hc1)

end Gates

end Shift

/-! ## Local commutation and table supports for a gauge pass

The pass only needs commutation at bookings inside its input zone. Disjoint
bookings are handled by support. The remaining pairs can be transported
from the original run by local equality, as can the working tables inside
the input zone.
-/

section Local
open I1TCover QUZ
variable {Y Y' : GState L} {R K Z V : Finset (Fin L)}

/-- Transfer commutation on a trimmed region. -/
theorem j5_transfer {P : PX.Params} (hRK : R ⊆ K) (hkZ : K ⊆ Z) (h : QLRun.LocEq K Y Y')
    (hz : QUSv.ZInv R Y.st) (bare : BareF Y.st) (hn : I1RPPass.NearOK P V K Y)
    (hp : PW.P2 Y) (hc : QLShell.AllClos R K Y) (hj : J5Z Z Y'.st) : J5Z R Y.st := by
  obtain ⟨E,hv⟩ := h
  have hb : ∀ (a : ASub K Y) src, (Y.st.atom a.1).kind = .bare src →
      (Y'.st.atom (E.ea a).1).kind = .bare src := by
    intro a src hk
    have he := E.ea_kind a
    rw [hk] at he
    generalize (Y'.st.atom (E.ea a).1).kind = k at he ⊢
    cases k <;> simp [I1ZDefs.eraseρ] at he ⊢
    exact he
  constructor
  · intro j src i hk hi hout
    by_cases hd : Disjoint (bareSites src) (Y.st.part.phys (Y.st.ord.entry i).book)
    · exact I1FTens.Loc.commute (bare j src hk).2.1 (hz.ordIn i hi) hd
    obtain ⟨s, hs, hi'⟩ := Finset.not_disjoint_iff.1 hd
    let a : ASub K Y := ⟨j,hc j ⟨s,Finset.mem_inter.2 ⟨(bare j src hk).2.2 hs, hi hi'⟩⟩⟩
    let o : OSub K Y := ⟨i,Finset.insert_subset (hRK (hi (hn.book.anchor i))) (hi.trans hRK)⟩
    have ht := hj.ord (E.ea a).1 src (E.eo o).1 (hb a src hk)
      (by rw [E.eo_book]; exact hi.trans (hRK.trans hkZ)) (by rw [E.eo_book]; exact hout)
    rw [hv.atom, hv.ord] at ht
    exact ht
  · intro j src q hk hq hout
    by_cases hd : Disjoint (bareSites src) (Y.st.part.phys (Y.st.pend.entry q).base)
    · exact I1FTens.Loc.commute (bare j src hk).2.1 (hz.pendIn q hq) hd
    obtain ⟨s, hs, hq'⟩ := Finset.not_disjoint_iff.1 hd
    let a : ASub K Y := ⟨j,hc j ⟨s,Finset.mem_inter.2 ⟨(bare j src hk).2.2 hs, hq hq'⟩⟩⟩
    have hqK := hq.trans hRK
    let p : PSub K Y := ⟨q,Finset.insert_subset (hqK (hp.sub q (hp.anchor q)))
      (Finset.union_subset (Finset.union_subset ((Y.st.part.phys_mono (hn.bb q)).trans hqK) hqK)
        ((hp.sub q).trans hqK)),(hp.ival q).2⟩
    have ht := hj.pend (E.ea a).1 src (E.ep p).1 (hb a src hk)
      (by rw [E.ep_base]; exact hqK.trans hkZ) (by rw [E.ep_base]; exact hout)
    rw [hv.atom, hv.pend] at ht
    exact ht

/-- A local comparison suffices for a whole working table when all its entries are visible. -/
theorem wtab_eq (h : QLRun.LocEq K Y Y') {B : Finset (Fin L)}
    (hk : ∀ j, IsTabOf Y.st j B → aSupp Y j ⊆ K)
    (hk' : ∀ j, IsTabOf Y'.st j B → aSupp Y' j ⊆ K) :
    DT.wtab Y.st B = DT.wtab Y'.st B := by
  obtain ⟨E,hv⟩ := h
  unfold DT.wtab
  refine Finset.sum_bij (fun j hj => (E.ea ⟨j,hk j (Finset.mem_filter.1 hj).2⟩).1) ?_ ?_ ?_ ?_
  · intro j hj
    have h0 := (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(QRLE.isTabOf_iff E ⟨j,hk j h0⟩).2 h0⟩
  · intro a ha b hb hab
    exact congrArg Subtype.val (E.ea.injective (Subtype.ext hab))
  · intro j hj
    have hjt := (Finset.mem_filter.1 hj).2
    let a : ASub K Y' := ⟨j, hk' j hjt⟩
    have ht := QRLE.isTabOf_iff E (E.ea.symm a) (B := B)
    rw [Equiv.apply_symm_apply] at ht
    refine ⟨(E.ea.symm a).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,ht.1 hjt⟩, ?_⟩
    exact congrArg Subtype.val (E.ea.apply_symm_apply a)
  · intro j hj
    exact (hv.atom ⟨j,hk j (Finset.mem_filter.1 hj).2⟩).symm

theorem tabs_iso (E : RIso Y Y') {B : Finset (Fin L)}
    (hk : ∀ j, IsTabOf Y.st j B → aSupp Y j ⊆ K) :
    ∀ j, IsTabOf Y'.st j B → aSupp Y' j ⊆ K := by
  intro j hj
  obtain ⟨i,rfl⟩ := E.ea.surjective j
  rw [rASupp E i]
  apply hk
  obtain ⟨ρ,hρ⟩ := hj
  have he := (rAtomMeta E i).1
  rw [hρ] at he
  unfold IsTabOf
  generalize (Y.st.atom i).kind = k at he ⊢
  cases k <;> simp [I1ZDefs.eraseρ] at he ⊢
  exact he.symm

variable {w w' : I1WRun.WSt L}

theorem tabs_cell (hr : RegF w) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) w.F)
    {c : Fin w.Y.st.part.n} (hc : clip L Pc.guard ⊆ w.Y.st.part.cell c) :
    ∀ j, IsTabOf w.Y.st j (clip L Pc.iv) → aSupp w.Y j ⊆ w.Y.st.part.cell c := by
  intro j hj
  refine Finset.union_subset (QUZ.F.tab_book_cell hr hPc hc hj) ?_
  obtain ⟨ρ,hρ⟩ := hj
  rw [hρ]
  exact (clip_mono (hr.K3 Pc (mem_regIn.mp hPc).1)).trans hc

/-- The frame hypotheses for a pass require no diagonalization in the gauge copy. -/
theorem frs_transfer (hRK : R ⊆ K) (hkZ : K ⊆ Z) (h : QLRun.LocEq K w'.Y w.Y)
    (E : RIso w.Y w'.Y) (hF : w'.F = w.F) (hr : RegF w) (hz : ZC Z w)
    (hz' : QUSv.ZInv R w'.Y.st) (hfa : FAZ R w'.Y.st) (hh : I1WHerm.HermSt w'.Y.st) :
    QUZp.FrS R w'.Y.st w'.F := by
  rw [hF]
  refine ⟨hfa,hh,?_,?_,?_,hr.K3⟩
  · intro Pc hPc hin
    unfold QUZf.InZ at hin
    rw [E.part_eq] at hin
    obtain ⟨d, hd, hdR⟩ := hin
    obtain ⟨hmem, ⟨s,hs⟩⟩ := mem_regIn.mp hPc
    obtain ⟨c,hc⟩ := hr.gcell Pc hmem ⟨s,hs⟩
    have he := (w.Y.st.part.cellOf_eq (hd hs)).symm.trans
      (w.Y.st.part.cellOf_eq (hc (clip_mono (hr.K3 Pc hmem) hs)))
    subst d
    have hk := fun j hj => (tabs_cell hr hPc hc j hj).trans (hdR.trans hRK)
    rw [wtab_eq h (tabs_iso E hk) hk]
    exact hz.tab _ hPc (hc.trans (hdR.trans (hRK.trans hkZ)))
  · intro Pc hPc
    rw [E.part_eq]
    intro c hc
    have ht := tabs_iso E (tabs_cell hr hPc hc)
    unfold DT.wtab
    refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
    exact (hz'.atom j).mono (Finset.union_subset_union
      (Finset.subset_union_left.trans (ht j (Finset.mem_filter.1 hj).2)) (Finset.Subset.refl _))
  · rw [E.part_eq]
    exact hr.gcell

end Local

/-! ## A gauge pass inside the comparison region

There are three nested regions. Thicken the output region by the pass
overhang, then use an additional atom diameter for the local comparison.
The input of the pass can therefore read the required commutations and
tables under the induction hypothesis.
-/

section Pass
open QRLE
variable {Da Cw Dr : ℕ → ℕ} {b : FH.BirthRec} {j : ℕ}

theorem ball_subset (ha : ZoneArith F γ Da Cw Dr) (hj : j ≤ b.k) :
    ballS L b.S (rK F γ b j) ⊆ KR F γ L b j := by
  intro i hi
  simp only [KR,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hj,fun m hm => ballS_mono _ ((ha b).2.2.1 m j hm hj).2 hi,fun m hm => ?_⟩
  have h1 := ((ha b).2.2.1 (m+1) j hm hj).2
  have h2 := (ha b).2.1 m (hm.trans_le hj)
  exact ballS_mono _ (by omega) hi

theorem kr_subset (F : QPRun.RuleFam) (γ : ℝ) (b : FH.BirthRec) (j : ℕ) :
    KR F γ L b j ⊆ zoneR F γ L b j := by
  intro i hi
  simp only [KR,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  exact ballS_mono _ (Nat.le_add_right _ _) (hi.2.1 j le_rfl)

theorem trim (ha : ZoneArith F γ Da Cw Dr) (hj : j ≤ b.k) (hS : 0 ≤ b.S.hi)
    (hpad : rKm F γ b j + (2 * Da j + Cw j + Dr j) + Da j ≤ rK F γ b j)
    {Y : GState L} (hd : QLPass.AllDiam (Da j) Y) :
    ∃ R, KmR F γ L b j ⊆ R ∧ R ⊆ KR F γ L b j ∧ QLShell.AllClos R (KR F γ L b j) Y ∧
      ∀ y ∈ KmR F γ L b j, ∀ z : Fin L, z.val ≤ y.val + (2 * Da j + Cw j + Dr j) →
        y.val ≤ z.val + (2 * Da j + Cw j + Dr j) → z ∈ R := by
  let ρ := 2 * Da j + Cw j + Dr j
  have hb : KmR F γ L b j ⊆ ballS L b.S (rKm F γ b j) := by
    intro i hi
    simp only [KmR,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    exact hi.2.2 j le_rfl
  refine ⟨ballS L b.S (rKm F γ b j + ρ), hb.trans (ballS_mono _ (Nat.le_add_right _ _)),
    (ballS_mono _ ((Nat.le_add_right _ _).trans hpad)).trans (ball_subset ha hj), ?_, ?_⟩
  · rintro a ⟨y,hy⟩ z hz
    obtain ⟨hyb,hyR⟩ := Finset.mem_inter.1 hy
    have hy' : y ∈ aSupp Y a := Finset.mem_union_left _ hyb
    have h1 := hd a y hy' z hz
    have h2 := hd a z hz y hy'
    exact ball_subset ha hj (ballS_mono _ hpad (ballS_grow b.S hS hyR (by omega) (by omega)))
  · intro y hy z h1 h2
    exact ballS_grow b.S hS (hb hy) (by omega) (by omega)

theorem singleton_congr {P P' : Partition L} (hp : P' = P) {a : Finset (Fin P.n)}
    {b' : Finset (Fin P'.n)} (h : P'.phys b' = P.phys a) (ha : ∃ c, a = {c}) :
    ∃ c, b' = {c} := by
  subst P'
  rwa [QULfVal.phys_inj P h]

theorem cell_iso {Y Y' : GState L} (E : RIso Y Y') {n : ℕ}
    (h : ∀ cl, ∀ y ∈ Y.st.part.cell cl, ∀ z ∈ Y.st.part.cell cl, z.val ≤ y.val + n) :
    ∀ cl, ∀ y ∈ Y'.st.part.cell cl, ∀ z ∈ Y'.st.part.cell cl, z.val ≤ y.val + n := by
  rwa [E.part_eq]

theorem pass_transfer {ω : Disorder} {w : I1WRun.WSt L}
    (ha : ZoneArith F γ Da Cw Dr) (hj : j ≤ b.k) (hS : 0 ≤ b.S.hi)
    (hpad : rKm F γ b j + (2 * Da j + Cw j + Dr j) + Da j ≤ rK F γ b j)
    (hm : ZMBody T F γ L e c Da Cw Dr b ω j)
    (hr : QUZ.RegF (rS T F γ L e c ω j))
    (hz : QUZ.ZC (zoneR F γ L b j) (rS T F γ L e c ω j))
    (E : RIso (rS T F γ L e c ω j).Y w.Y) (hF : w.F = (rS T F γ L e c ω j).F)
    (h : QLRun.LocEq (KR F γ L b j) w.Y (rS T F γ L e c ω j).Y)
    (hn : I1RPPass.NearOK (WT F T.fp γ ω).P (KmR F γ L b j) (KR F γ L b j) w.Y)
    (hp : PW.P2 w.Y) (hh : I1WHerm.HermSt w.Y.st) (hb : QUZ.BareF w.Y.st)
    (hs : QUSv.ZInv (zoneR F γ L b j) w.Y.st) (hf : QUZ.FAZ (zoneR F γ L b j) w.Y.st) :
    QUSv.ZInv (KmR F γ L b j) (FC.wPassC T.fp (WT F T.fp γ ω) w).st := by
  obtain ⟨_,_,ht,hd,hcell,hrec,_⟩ := hm
  have hd' := QULk.allDiam_of_rIso E.symm hd
  obtain ⟨R,hMR,hRK,hcl,hreach⟩ := trim ha hj hS hpad hd'
  have hKZ := kr_subset (L := L) F γ b j
  have hs' := hs.anti (hRK.trans hKZ)
  have fr := frs_transfer hRK hKZ h E hF hr hz hs' (hf.anti (hRK.trans hKZ)) hh
  have hj5 := j5_transfer hRK hKZ h hs' hb hn hp hcl hz.j5
  have ht' : ∀ i, (w.Y.st.atom i).IsTable → ∃ cl, (w.Y.st.atom i).book = {cl} := by
    intro i hi
    obtain ⟨j',rfl⟩ := E.ea.surjective i
    exact singleton_congr E.part_eq (rAtomMeta E j').2 (ht j' ((QULe.isTable_rIso E j').1 hi))
  have hrec' : ∀ i ∈ Weak.sel (WT F T.fp γ ω).P w.Y.st,
      ∀ y ∈ w.Y.st.part.phys (w.Y.st.ord.entry i).book,
      ∀ z ∈ w.Y.st.part.phys (w.Y.st.ord.entry i).book, z.val ≤ y.val + Dr j := by
    intro i hi
    obtain ⟨i',rfl⟩ := E.eo.surjective i
    rw [rOrdBook E]
    exact hrec i' ((QRS5V.mem_sel_rIso _ E i').1 hi)
  obtain ⟨Oh,hpass⟩ := passS_of_meta T.fp (WT F T.fp γ ω) (x := w) ⟨hs',fr,hj5⟩ hb hn.book.ord
    (fun i hi => (hn.book.pos i hi).2) ht' hMR hd' (cell_iso E hcell) hrec' le_rfl hreach
  exact zinv_wPassS T.fp (WT F T.fp γ ω) (x := w) hpass

end Pass

/-! ## The clock induction for a mixed gauge run

Before a pass we have supports on the full zone. The pass leaves support
on the comparison box. The provider step then gives the next full zone.
The induction is conditional only on the local comparisons up to the
current clock, precisely as in the eight gauge clauses.
-/

section Clock
open QRLE
variable {Da Cw Dr : ℕ → ℕ} {b : FH.BirthRec} {j : ℕ}

theorem p2_own (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc)
    (hfp : T.fp.ϑ = T.ϑ) (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H)
    (hh : c.hist = FH.Hist.restrict Q H) (ω : Disorder) :
    PW.P2 (rS T F γ L e c ω j).Y := by
  rw [rS, run_mSide]
  unfold QRM11L.runD QRM11L.startD
  rw [WT_eq_wpar T F γ ω hfp, hh]
  exact (QPD3.runM_res T F γ L ω (maskFn (Qu e) c) Q hL hA j).roster.p2

theorem rot_ref (ρ : QPFRow.FormalRow) (x : ρ.κ → ℝ) (j : ℕ) (V : Finset (Fin ρ.L))
    (hr : QUGCfStep.RotSupp (fun q => (ownS ρ x).R j q
      (zst ρ.par' 0 ρ.hist (ownS ρ x) j)) (birthsAt ρ.hist j) V) :
    QUGCfStep.RotSupp (fun q => QPFRowGen.refG ρ x (j,q)) (birthsAt ρ.hist j) V := by
  rw [zst_ownS] at hr
  exact hr

theorem shift (par : I1FRun.Params) (D : Diag L) (s : Side L) {H' : I1Hist.Hist}
    {Z Z' V : Finset (Fin L)} (hV : V ⊆ Z) (hZ : Z' ⊆ QUSv.zoneStep V (birthsAt H' j))
    (hs : QUSv.ZInv V (zst par 0 H' s j).st)
    (hf : QUZ.FAZ Z (zst par 0 H' s j).st)
    (hg : QUSv.GuardSepZ s.W.P (zst par 0 H' s j) (birthsAt H' j) V)
    (hc : ∀ τ : TIx L (birthsAt H' j),
      (sPart L (regN par 0 H' s j)).cell (sCell (regN par 0 H' s j) (birthsAt H' j) τ) =
        clip L (I1VCompose.tS τ))
    (hr : QUGCfStep.RotSupp (fun q => s.R j q (zst par 0 H' s j)) (birthsAt H' j) V) :
    QUSv.ZInv Z' (run par 0 H' s (j+1)).Y.st ∧ QUZ.FAZ Z' (run par 0 H' s (j+1)).Y.st := by
  let cn := fun τ : TIx L (birthsAt H' j) => s.cn j ((birthsAt H' j).get τ.1)
  let r := fun q => s.R j q (zst par 0 H' s j)
  rw [run_succ]
  exact ⟨(QRS5.zinv_stepT s.W.P _ _ _ D hs (Finset.Subset.refl _) hg hc r hr cn).anti hZ,
    (gate_step s.W.P _ _ _ r cn (hf.anti hV) hg hc hr).anti hZ⟩

end Clock

/-! ## Padding arithmetic for F3g -/

section Facts
open QRLE

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem pad_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (b : FH.BirthRec)
    (j : ℕ) (hj : j ≤ b.k) :
    rKm (QXFinal3.F3g Crec P q) γ b j +
      (2 * (617 * QPConstEx.aT (j+1)) + QUZi.cellB (QXFinal3.F3g Crec P q) j +
        313 * QPConstEx.aT (j+1)) + 617 * QPConstEx.aT (j+1) ≤ rK (QXFinal3.F3g Crec P q) γ b j := by
  have h := (zoneArith_F3g (Crec := Crec) P q γ (d := 2000) le_rfl b).1 j hj
  have hc := QUZi.cellB_le (QXFinal3.F3g Crec P q) j
  beta_reduce at h
  omega

end Facts

end QAGauge
