import imbrie.QATestsFormal
import imbrie.QATestsPersist
import imbrie.QRCol0Roster
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1YDefs
import imbrie.I1ZDefs
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCdStmt
import imbrie.QUSurForm
import imbrie.QXFinal3

/-! # Support from witness atoms and cells

A local booking whose cells all meet a set carried by one witness atom
or one stored witness cell lies inside the assigned birth's guard. This
applies to every bare atom and to initial words of the witness which have
reached promotion by the birth clock.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.PW PX.RS I1OpRun I1OpStep QPT1Def QPT1Price QPRLT1
open QRCLS (Wp)
open QUGCdStmt (passD)

section Guard
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

/-- A set is carried by one surviving witness atom or one stored witness cell. -/
def Carried (Z : GState L) (R : PP.Reg) (U : Finset (Fin L)) : Prop :=
  (∃ a : Z.st.aIdx, ¬ (Z.st.atom a).IsTable ∧ U ⊆ Z.st.part.phys (Z.st.atom a).book) ∨
    ∃ d ∈ R.cells, U ⊆ clip L d

/-- Physical booking in a partition coarser than the local one absorbs
every local cell meeting the booking. -/
theorem cell_absorb {X Y : Partition L} (hr : X.Refines Y)
    {A : Finset (Fin Y.n)} {c : Fin X.n} {z : Fin L}
    (hz : z ∈ X.cell c) (ha : z ∈ Y.phys A) : X.cell c ⊆ Y.phys A := by
  obtain ⟨d, hd⟩ := hr c
  rw [Partition.mem_phys, Y.cellOf_eq (hd hz)] at ha
  exact hd.trans (Y.cell_subset_phys ha)

/-- The actual witness partition is obtained from the cells of its register. -/
theorem stored_witness (hw : RowWit F par' γ L e r ω H μ j) (t : ℕ) :
    I1TAdm.StoredOK (Wp F par' γ L ω μ H t).st (runT F par' γ L ω μ H t).F := by
  cases t with
  | zero =>
    intro d hd
    change d ∈ ([] : List PP.Iv) at hd
    cases hd
  | succ t =>
    have hd : (runT F par' γ L ω μ H (t + 1)).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
      rw [(QRCLS.runT_kF hw _).2]
      exact (I1Geom.fwf (QUGSep.admG_wit hw) _).cells_disjoint
    exact (I1TAdm.partOK_partOf (L := L) _ hd).2

/-- Every local cell is contained in a witness cell, independently of the point. -/
theorem local_refines_witness (hw : RowWit F par' γ L e r ω H μ j) (D : Diag L)
    (y : coords e → ℝ) (ht : t ≤ j) :
    (passD F par' γ L e r D y t).st.part.Refines (Wp F par' γ L ω μ H t).st.part := by
  have hP := QUGCdReg2.pcoh_runLD hw D y t (by omega)
  intro c
  obtain ⟨z, hz⟩ := (passD F par' γ L e r D y t).st.part.cell_nonempty c
  refine ⟨(Wp F par' γ L ω μ H t).st.part.cellOf z, ?_⟩
  cases h : (QUGCbStmt.runLD F par' γ L e r D y t).Y.st.isPart c with
  | false =>
    obtain ⟨x, hx, -⟩ := hP.free c h
    have hcell : (passD F par' γ L e r D y t).st.part.cell c = {x} := hx
    rw [hcell, Finset.mem_singleton] at hz
    rw [hcell, ← hz, Finset.singleton_subset_iff]
    exact Partition.mem_cellOf _ _
  | true =>
    obtain ⟨d, hd, he⟩ := hP.stored c h
    have hcell : (passD F par' γ L e r D y t).st.part.cell c = clip L d := he
    rw [hcell] at hz ⊢
    have hF : (QUGCbStmt.runLD F par' γ L e r D y t).F = I1Geom.fReg F.par (decH r.1) t :=
      QUGCdPair.runLD_F D y t
    have hA := QUGSep.admG_wit hw
    rw [hF, QUGCdReg.fReg_decH hw (by omega), (I1HistLoc.fReg_restrict hA (Qiv e) t).2] at hd
    have hd' : d ∈ (runT F par' γ L ω μ H t).F.cells := by
      rw [(QULj.F_runT L ω μ H hA.1 t).1]
      exact (List.mem_filter.mp hd).1
    exact (stored_witness hw t d hd' z hz).symm.subset

/-- The original set can be enlarged to the local cells it meets. -/
theorem carried_cells {Z Z' : GState L} {R : PP.Reg} (hr : Z.st.part.Refines Z'.st.part)
    (hok : I1TAdm.StoredOK Z'.st R) {U : Finset (Fin L)} (hu : Carried Z' R U)
    {B : Finset (Fin Z.st.part.n)} (hc : ∀ c ∈ B, (Z.st.part.cell c ∩ U).Nonempty) :
    Carried Z' R (Z.st.part.phys B) := by
  have sub : ∀ A : Finset (Fin Z'.st.part.n), U ⊆ Z'.st.part.phys A →
      Z.st.part.phys B ⊆ Z'.st.part.phys A := by
    intro A hA z hz
    obtain ⟨w, hw⟩ := hc _ (Z.st.part.mem_phys.mp hz)
    obtain ⟨hwc, hwu⟩ := Finset.mem_inter.mp hw
    exact cell_absorb hr hwc (hA hwu) (Z.st.part.mem_cellOf z)
  rcases hu with ⟨a, hnt, h⟩ | ⟨d, hd, h⟩
  · exact Or.inl ⟨a, hnt, sub _ h⟩
  · refine Or.inr ⟨d, hd, ?_⟩
    intro z hz
    obtain ⟨w, hw⟩ := hc _ (Z.st.part.mem_phys.mp hz)
    have hcell := hok d hd w (h (Finset.mem_inter.mp hw).2)
    have he : Z'.st.part.phys {Z'.st.part.cellOf w} = clip L d :=
      (Z'.st.part.phys_singleton _).trans hcell
    rw [← he] at h ⊢
    exact sub _ h hz

/-- A carried booking assigned to a local birth lies wholly inside the guard. -/
theorem book_sub_guard_of_carried (hw : RowWit F par' γ L e r ω H μ j)
    {Z : GState L} (τ : TIx L (birthsAt (decH r.1) t)) {a : Z.st.aIdx}
    (ha : AsgAtom Z (tB τ) a) (hnt : ¬ (Z.st.atom a).IsTable)
    (hc : Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F
      (Z.st.part.phys (Z.st.atom a).book)) :
    Z.st.part.phys (Z.st.atom a).book ⊆ clip L (I1VCompose.tS τ) := by
  obtain ⟨b, hb, hbB⟩ := QFT2sPadGeoAbs.asg_site ha hnt
  refine Finset.Subset.trans ?_ (QRCLS.wSites_sub_tS hw τ)
  rcases hc with ⟨a', hnt', h⟩ | ⟨d, hd, h⟩
  · refine h.trans (QRCLS.phys_sub_wSites ?_ hnt')
    apply (I1RLStep.asgAtom_iff _ _ _).2
    rw [QULa.aset_of_not_table hnt']
    exact ⟨b, Finset.mem_inter.mpr ⟨h hb, hbB⟩⟩
  · exact h.trans (QRCLS.cell_sub_wSites hd
      (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨b, h hb, hbB⟩)))

/-- Every witness non-table atom has a descendant covering its original
physical booking at every later clock, including after absorption. -/
theorem carried_of_witness_atom (hw : RowWit F par' γ L e r ω H μ j) {s : ℕ} (hst : s ≤ t)
    {a : (Wp F par' γ L ω μ H s).st.aIdx} (hnt : ¬ ((Wp F par' γ L ω μ H s).st.atom a).IsTable)
    {U : Finset (Fin L)} (hu : U ⊆ (Wp F par' γ L ω μ H s).st.part.phys
      ((Wp F par' γ L ω μ H s).st.atom a).book) :
    Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F U := by
  rcases QRCLS.atomPersist F par' γ L e r ω H μ j hw s t hst a hnt with
    ⟨b, hnt', h⟩ | ⟨d, hd, h⟩
  · exact Or.inl ⟨b, hnt', hu.trans h⟩
  · exact Or.inr ⟨d, hd, hu.trans h⟩

/-- A bare site or bond is carried at every witness clock. -/
theorem carried_bare (hw : RowWit F par' γ L e r ω H μ j) (t : ℕ) (b : Fin L ⊕ Fin (L + 1)) :
    Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F (bareSites b) := by
  let a : (Wp F par' γ L ω μ H 0).st.aIdx := Sum.inl (Sum.inl b)
  have hk : ((Wp F par' γ L ω μ H 0).st.atom a).kind = .bare b := rfl
  refine carried_of_witness_atom hw (Nat.zero_le t) (a := a) ?_ ?_
  · rintro ⟨K, ρ, h⟩
    rw [hk] at h
    cases h
  · exact (QULa.phys_meeting_single (bareSites b)).symm.subset

/-- Every assigned bare atom is booked entirely within its guard at every clock,
including both the exterior and the interior cases. -/
theorem bare_booking (hw : RowWit F par' γ L e r ω H μ j) (D : Diag L) (y : coords e → ℝ)
    (ht : t ≤ j) (τ : TIx L (birthsAt (decH r.1) t))
    {a : (passD F par' γ L e r D y t).st.aIdx}
    (ha : AsgAtom (passD F par' γ L e r D y t) (tB τ) a)
    {b : Fin L ⊕ Fin (L + 1)} (hk : ((passD F par' γ L e r D y t).st.atom a).kind = .bare b) :
    (passD F par' γ L e r D y t).st.part.phys ((passD F par' γ L e r D y t).st.atom a).book ⊆
      clip L (I1VCompose.tS τ) := by
  refine book_sub_guard_of_carried hw τ ha ?_
    (carried_cells (Z := passD F par' γ L e r D y t) (local_refines_witness hw D y ht)
      (stored_witness hw t) (carried_bare hw t b) (QUSur.bareCell_loc hw D y ht a b hk))
  rintro ⟨K, ρ, h⟩
  rw [hk] at h
  cases h

end Guard

end QATests

end

/-! # Hard chains at every clock

The prefix roster supplies a hard word even for intervals too long for
selection at clock zero. Its unselected record is promoted by the time its
grade falls below the current threshold. Persistence includes absorption by
a register cell, so the guard argument works at every later clock.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL ImbrieModel PX PX.PW PX.SB PX.FC I1ZDefs I1YDefs QPT1Def QPT1Price QPRLT1
open Birth.Geometry (Ival)
open QRCol0 (Live inOrd_yRun)
open QRCLS (Wp)

variable {L : ℕ}

/-- Roster word of exact grade, with no upper bound on its length.
This uses the prefix construction of `QRCol0.sel_record_of_hard`. -/
theorem record_of_hard (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (plus : Config L) (h1 : 2 ≤ P.a 1) {a : ℤ} {T : ℕ} (ha : 0 ≤ a)
    (hb : a + T < (L : ℤ)) (hh : ∀ y : ℤ, a ≤ y → y ≤ a + T → μ (0 + y) = true) :
    ∃ i : (startStYm P n μ ω 0 L plus).ord.idx,
      ((startStYm P n μ ω 0 L plus).ord.entry i).grade = max (T + 1) (P.a 1) ∧
      (startStYm P n μ ω 0 L plus).part.phys ((startStYm P n μ ω 0 L plus).ord.entry i).book =
        buf (⟨a, T⟩ : Ival) := by
  have hK : 1 ≤ K P := by unfold K; omega
  have hKa : K P + 1 = P.a 1 := by unfold K; omega
  obtain ⟨d, hd⟩ : ∃ d, d = max (T + 1) (P.a 1) := ⟨_, rfl⟩
  have hd1 : K P + 1 ≤ d := by omega
  have hd2 : T + 1 ≤ d := by omega
  obtain ⟨j, hj⟩ : ∃ j : (ordFamR (yOut P μ 0 L)).idx,
      Live (⟨a, T⟩ : Ival) d ((ordFamR (yOut P μ 0 L)).term j) :=
    inOrd_yRun (N := K P) (mask := μ) (o := 0) (L := L) hK hd1 hd2 ha hb hh (K P) hK le_rfl
  have hkeep : KeepZ ((ordFamR (yOut P μ 0 L)).term j) := by
    show ∃ y : Fin L, (y.val : ℤ) = ((ordFamR (yOut P μ 0 L)).term j).visit.lo
    rw [hj.1]
    exact ⟨⟨a.toNat, by omega⟩, by show ((a.toNat : ℕ) : ℤ) = a; omega⟩
  have hwt : ((ordFamR (yOut P μ 0 L)).term j).wt ≠ 0 := ne_of_gt hj.2.2
  let i : (startStYm P n μ ω 0 L plus).ord.idx := ⟨⟨j, hkeep⟩, hwt⟩
  have hgrade : ((startStYm P n μ ω 0 L plus).ord.entry i).grade = d := by
    show ((ordFamR (yOut P μ 0 L)).term j).deg = d
    exact hj.2.1

  refine ⟨i, hgrade.trans hd, ?_⟩
  show (Partition.single L).phys (buf ((ordFamR (yOut P μ 0 L)).term j).visit) = _
  rw [PX.phys_single, hj.1]
  rfl

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- Every hard interval below the current promotion threshold, together
with its one-site buffer, is covered by one atom or one stored cell. -/
theorem carried_hard (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j)
    (h1 : 2 ≤ (F.P γ).a 1) (hscale : (F.P γ).a 1 < (F.P γ).a (t + 2))
    {V : Ival} (hV0 : 0 ≤ V.lo) (hV1 : V.hi < (L : ℤ))
    (hh : ∀ y : ℤ, V.lo ≤ y → y ≤ V.hi → μ (0 + y) = true)
    (hlen : V.len < (F.P γ).a (t + 2)) :
    Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F (buf V) := by
  obtain ⟨i, hg, hb⟩ := record_of_hard (F.Pr γ ω) (F.n γ) μ ω (F.plus L) h1
    (a := V.lo) (T := V.span) hV0 hV1 hh
  have hsub : buf V ⊆ (QUSw.Xw0 F par' γ L ω μ H).part.phys
      ((QUSw.Xw0 F par' γ L ω μ H).ord.entry i).book := hb.symm.subset
  by_cases hi : i ∈ Weak.sel (F.Pr γ ω) (QUSw.Xw0 F par' γ L ω μ H)
  · let a : (Wp F par' γ L ω μ H 0).st.aIdx := Sum.inr ⟨i, QUSw.mem_short_rowWit hL hw 0 hi⟩
    refine carried_of_witness_atom hw (Nat.zero_le t) (a := a) ?_ hsub
    rintro ⟨K', ρ, hK⟩
    change AtomKind.pos _ _ _ _ = AtomKind.table K' ρ at hK
    cases hK
  · let g : (Wp F par' γ L ω μ H 0).st.ord.idx := Sum.inl ⟨i, hi⟩
    have hlt : ((Wp F par' γ L ω μ H 0).st.ord.entry g).grade < (F.P γ).a (t + 2) :=
      lt_of_eq_of_lt hg (max_lt hlen hscale)
    obtain ⟨m, -, hmt, a, hnt, ha⟩ :=
      QRCLS.recPromote_of_legal (par' := par') hL L e r ω H μ j hw 0 t (Nat.zero_le _) g hlt
    exact carried_of_witness_atom hw hmt (a := a) hnt (hsub.trans ha)

/-- Any subset of a carried set has the same witness. -/
theorem carried_mono {Z : GState L} {R : PP.Reg} {U V : Finset (Fin L)}
    (h : Carried Z R V) (hu : U ⊆ V) : Carried Z R U := by
  rcases h with ⟨a, hnt, ha⟩ | ⟨d, hd, ha⟩
  · exact Or.inl ⟨a, hnt, hu.trans ha⟩
  · exact Or.inr ⟨d, hd, hu.trans ha⟩

/-- A gap neither covered by a bond nor by a buffered hard chain.
Its open interior is nonempty and either reaches the scale or contains
a soft site of the witness mask. -/
def Gap (μ : ℤ → Bool) (g : ℕ) (x y : Fin L) : Prop :=
  min x.val y.val + 2 ≤ max x.val y.val ∧
    (min x.val y.val + g + 1 ≤ max x.val y.val ∨
      ∃ z : ℤ, (min x.val y.val : ℕ) < z ∧ z < (max x.val y.val : ℕ) ∧ μ z = false)

/-- The obstruction to carrying two sites has a concrete geometric form. -/
theorem gap_of_not_carried (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j)
    (h1 : 2 ≤ (F.P γ).a 1) (hscale : (F.P γ).a 1 < (F.P γ).a (t + 2))
    {x y : Fin L}
    (hn : ¬ Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F {x, y}) :
    Gap μ ((F.P γ).a (t + 2)) x y := by
  have hs : min x.val y.val + 2 ≤ max x.val y.val := by
    by_contra h
    let k : Fin (L + 1) := ⟨max x.val y.val, by omega⟩
    apply hn
    refine carried_mono (carried_bare hw t (Sum.inr k)) ?_
    intro z hz
    rw [PX.mem_bareSites_inr]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> dsimp [k] <;> omega
  refine ⟨hs, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hsmall
  by_contra hnsoft
  let V : Ival := ⟨(min x.val y.val : ℕ) + (1 : ℤ), max x.val y.val - min x.val y.val - 2⟩
  have hv0 : V.lo = (min x.val y.val : ℕ) + (1 : ℤ) := rfl
  have hv1 : V.hi = (max x.val y.val : ℕ) - (1 : ℤ) := by
    change V.lo + ((max x.val y.val - min x.val y.val - 2 : ℕ) : ℤ) = _
    omega
  have hlen : V.len < (F.P γ).a (t + 2) := by
    change max x.val y.val - min x.val y.val - 2 + 1 < _
    omega
  have hh : ∀ z : ℤ, V.lo ≤ z → z ≤ V.hi → μ (0 + z) = true := by
    intro z ha hb
    rw [zero_add]
    cases hz : μ z with
    | true => rfl
    | false => exact absurd ⟨z, by omega, by omega, hz⟩ hnsoft
  apply hn
  refine carried_mono (carried_hard hL hw h1 hscale (V := V) (by omega) (by omega) hh hlen) ?_
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rw [buf, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> rcases hz with rfl | rfl <;> omega

end QATests

end

/-! # The remaining positive atoms in the guard comparison

An exterior site of the physical booking and a site assigned to the birth
give two different cells. Every pair of points in these cells crosses a
gap of the witness mask or spans more than the promotion scale. The result
passes through the formal/completed roster correspondence.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS I1OpRun I1OpStep QPT1Def QPT1Price QPRLT1
open QRCLS (Wp)
open QUGCdStmt (passD)
open QUSur (formD)

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- All points from two local cells on opposite sides of the guard comparison
are separated by a witness gap. -/
theorem cell_gap (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (h1 : 2 ≤ (F.P γ).a 1)
    (D : Diag L) (u : coords e → ℝ) (ht : t ≤ j) (τ : TIx L (birthsAt (decH r.1) t))
    {b z : Fin L} (hbB : b ∈ clip L (tB τ)) (hzS : z ∉ clip L (I1VCompose.tS τ))
    {x y : Fin L}
    (hx : x ∈ (passD F par' γ L e r D u t).st.part.cell
      ((passD F par' γ L e r D u t).st.part.cellOf b))
    (hy : y ∈ (passD F par' γ L e r D u t).st.part.cell
      ((passD F par' γ L e r D u t).st.part.cellOf z)) :
    Gap μ ((F.P γ).a (t + 2)) x y := by
  apply gap_of_not_carried hL hw h1 (hL.valid.a_mono (by omega : 1 < t + 2))
  intro hxy
  let Z := passD F par' γ L e r D u t
  let A : Finset (Fin Z.st.part.n) := {Z.st.part.cellOf b, Z.st.part.cellOf z}
  have hc : Carried (Wp F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F (Z.st.part.phys A) := by
    refine carried_cells (Z := Z) (local_refines_witness hw D u ht) (stored_witness hw t) hxy ?_
    intro c hc
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩
    · exact ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩
  have hb : b ∈ Z.st.part.phys A := Z.st.part.mem_phys.mpr (by simp [A])
  have hz : z ∈ Z.st.part.phys A := Z.st.part.mem_phys.mpr (by simp [A])
  apply hzS
  apply QRCLS.wSites_sub_tS hw τ
  rcases hc with ⟨a, hnt, h⟩ | ⟨d, hd, h⟩
  · refine QRCLS.phys_sub_wSites ?_ hnt (h hz)
    apply (I1RLStep.asgAtom_iff _ _ _).2
    rw [QULa.aset_of_not_table hnt]
    exact ⟨b, Finset.mem_inter.mpr ⟨h hb, hbB⟩⟩
  · exact QRCLS.cell_sub_wSites hd
      (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨b, h hb, hbB⟩)) (h hz)

/-- Metadata of a possible exception to the booking comparison. -/
def GapSource (μ : ℤ → Bool) (g : ℕ) (Cph : ℝ) (k : AtomKind L) : Prop :=
  ∃ p x α I0, k = .pos p x α I0 ∧ p < g ∧ PKOutputs.IsInterval I0 ∧
    (I0.card : ℝ) ≤ Cph * p ∧ ∃ v ∈ I0, ∃ w ∈ I0, Gap μ g v w

/-- A failed booking comparison in the completed run has a positive source
interval containing a gap. -/
theorem gapSource_pass (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (h1 : 2 ≤ (F.P γ).a 1)
    (D : Diag L) (u : coords e → ℝ) (ht : t ≤ j) (τ : TIx L (birthsAt (decH r.1) t))
    {a : (passD F par' γ L e r D u t).st.aIdx}
    (ha : AsgAtom (passD F par' γ L e r D u t) (tB τ) a)
    (hnt : ¬ ((passD F par' γ L e r D u t).st.atom a).IsTable)
    (hbad : ¬ (passD F par' γ L e r D u t).st.part.phys
      ((passD F par' γ L e r D u t).st.atom a).book ⊆ clip L (I1VCompose.tS τ)) :
    GapSource μ ((F.P γ).a (t + 2)) (F.P γ).Cph ((passD F par' γ L e r D u t).st.atom a).kind := by
  rcases hk : ((passD F par' γ L e r D u t).st.atom a).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact absurd (bare_booking hw D u ht τ ha hk) hbad
  · let X := (passD F par' γ L e r D u t).st.part
    have h := QUSur.posGeo_loc hL hw D u ht
    have hp : p < (F.P γ).a (1 + t + 1) := h.grade a p x α I0 hk
    rw [show 1 + t + 1 = t + 2 by omega] at hp
    obtain ⟨b, hb, hbB⟩ := QFT2sPadGeoAbs.asg_site ha hnt
    obtain ⟨z, hz, hzS⟩ := Finset.not_subset.mp hbad
    obtain ⟨v, hv⟩ := h.cell a p x α I0 hk _ (X.mem_phys.mp hb)
    obtain ⟨w, hw'⟩ := h.cell a p x α I0 hk _ (X.mem_phys.mp hz)
    rw [Finset.mem_inter] at hv hw'
    exact ⟨p, x, α, I0, rfl, hp, h.iv a p x α I0 hk, h.len a p x α I0 hk, v, hv.2, w, hw'.2,
      cell_gap hL hw h1 D u ht τ hbB hzS hv.1 hw'.1⟩
  · exact absurd ⟨K, ρ, hk⟩ hnt

/-- The same restriction on the formal roster. -/
theorem gapSource_form (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (h1 : 2 ≤ (F.P γ).a 1)
    (D : Diag L) (u : coords e → ℝ) (ht : t ≤ j) (τ : TIx L (birthsAt (decH r.1) t))
    {a : (formD F par' γ L e r D u t).st.aIdx}
    (ha : AsgAtom (formD F par' γ L e r D u t) (tB τ) a)
    (hnt : ¬ ((formD F par' γ L e r D u t).st.atom a).IsTable)
    (hbad : ¬ (formD F par' γ L e r D u t).st.part.phys
      ((formD F par' γ L e r D u t).st.atom a).book ⊆ clip L (I1VCompose.tS τ)) :
    GapSource μ ((F.P γ).a (t + 2)) (F.P γ).Cph ((formD F par' γ L e r D u t).st.atom a).kind := by
  obtain ⟨iso⟩ := QUSur.rIso_loc (par' := par') (r := r) hL D u t
  obtain ⟨i, rfl⟩ := iso.ea.surjective a
  obtain ⟨hm, hb⟩ := I1RLDefs.rAtomMeta iso i
  rw [hb] at hbad
  obtain ⟨p, x, α, I0, hk, hs⟩ := gapSource_pass hL hw h1 D u ht τ
    ((QULe.asgAtom_rIso iso (tB τ) i).1 ha) (fun h => hnt ((QULe.isTable_rIso iso i).2 h)) hbad
  refine ⟨p, x, α, I0, ?_, hs⟩
  rw [hk] at hm
  cases he : ((formD F par' γ L e r D u t).st.atom (iso.ea i)).kind with
  | bare b =>
    rw [he] at hm
    change AtomKind.bare b = AtomKind.pos p x α I0 at hm
    cases hm
  | pos p' x' α' J =>
    rw [he] at hm
    exact hm
  | table d ρ =>
    rw [he] at hm
    change AtomKind.table d 0 = AtomKind.pos p x α I0 at hm
    cases hm

end QATests

end

/-! # Point and formal strip estimates restricted to individual sites

The only open comparisons in these reductions concern nonzero promoted
operators at an exterior booked site and a source interval with a gap.
All estimates use the original test hypotheses and earlier clocks.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX.PW PX.RS I1OpRun I1OpStep QPT1Def QPT1Price QPRLT1 QXFinal3
open QUGCdStmt (passD)
open QUSur (formD)

/-- The single-site estimate needed for an assigned atom. -/
def GapEstimate {L : ℕ} (μ : ℤ → Bool) (g : ℕ) (Cph : ℝ)
    (Z : GState L) (a : Z.st.aIdx) (U : Finset (Fin L)) : Prop :=
  (Z.st.atom a).op ≠ 0 → GapSource μ g Cph (Z.st.atom a).kind →
    ∀ z ∈ Z.st.part.phys (Z.st.atom a).book, z ∉ U →
      MFI.SupportedOn ({z} : Finset (Fin L))ᶜ (Z.st.atom a).op

/-- Only gap sources can contribute to a support defect. -/
theorem support_of_gap {L : ℕ} {μ : ℤ → Bool} {g : ℕ} {Cph : ℝ}
    {Z : GState L} {a : Z.st.aIdx} {S U : Finset (Fin L)}
    (hb : MFI.SupportedOn (Z.st.part.phys (Z.st.atom a).book) (Z.st.atom a).op)
    (hS : S ⊆ U)
    (hsrc : ¬ Z.st.part.phys (Z.st.atom a).book ⊆ S → GapSource μ g Cph (Z.st.atom a).kind)
    (h : GapEstimate μ g Cph Z a U) : MFI.SupportedOn U (Z.st.atom a).op := by
  by_cases hz : (Z.st.atom a).op = 0
  · rw [hz]
    exact QPRLV2.supp_zero' _
  intro z hu P
  by_cases hzb : z ∈ Z.st.part.phys (Z.st.atom a).book
  · have hbad : ¬ Z.st.part.phys (Z.st.atom a).book ⊆ S := fun hs => hu (hS (hs hzb))
    exact h hz (hsrc hbad) z hzb hu z (by simp) P
  · exact hb z hzb P

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Completed point estimate restricted to nonzero positive sources with a gap. -/
def PointGap (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) (q : Par)
    (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  let F := F3g C P q
  ∀ L e (r : RowKey) ω H μ j, RowWit F par' γ L e r ω H μ j → QFT2sAuditR2.KQ L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf F.par e, 1 ≤ t →
    QFTyIPC.PtDLt F par' γ L e r y t → QFT2sStepF.OpBelow C P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t)) (a : (passD F par' γ L e r (F.D L) y t).st.aIdx),
        ¬ (I1WRun.boxS F.bp (F.P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (passD F par' γ L e r (F.D L) y t) (tB τ) a →
        GapEstimate μ ((F.P γ).a (t + 2)) (F.P γ).Cph (passD F par' γ L e r (F.D L) y t) a
          ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg C P q 833 0 L e j t) ∪
            QRCov.freeDec (passD F par' γ L e r (F.D L) y t) e)

/-- The reduced completed estimate implies the entire point strip at 833. -/
theorem point_of_gap {par' : I1FRun.Params} (hγ : (F3g Crec P q).InRange γ)
    (h : PointGap Crec P q par' γ) : QFT2sAuditR2.CollarStripPtSQ Crec P q par' γ := by
  intro L e r ω H μ j hw hK y t ht ht1 hy hop τ a hbox ha hnt
  have hL := QUDRFin.legal_F3g P q hγ
  have ht' := ht.trans_eq (QUSur.jOf_wit hL hw)
  exact support_of_gap (Z := passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t)
    (a := a) (S := clip L (I1VCompose.tS τ)) (QFT2sInB.inBookS Crec hγ L e r ω H μ j hw y t ht hop a hnt)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (gapSource_pass hL hw (by show 2 ≤ QPConstEx.aT 1; decide) ((F3g Crec P q).D L) y ht' τ ha hnt)
    (h L e r ω H μ j hw hK y t ht ht1 hy hop τ a hbox ha)

/-- Formal estimate at a given point of a witness with mask `μ`. -/
def FormalGap (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) (q : Par) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (r : RowKey) (j : ℕ) (y : coords e → ℝ) (μ : ℤ → Bool) : Prop :=
  let F := F3g C P q
  ∀ k < j, 1 ≤ k →
    QFTyIPC.TestsLt F q.par1 γ L (ofBox e y) (maskL e r) (decH r.1) e k →
    (∀ m < k, QUSur.OpInForm F q.par1 γ L e r (F.D L) y m) →
    ∀ τ : TIx L (birthsAt (decH r.1) k),
      ¬ clip L (I1VCompose.tS τ) ⊆ QUFinP.KmBg C P q 4000 0 L e j k →
      ∀ a : (formD F q.par1 γ L e r (F.D L) y k).st.aIdx,
        AsgAtom (formD F q.par1 γ L e r (F.D L) y k) (tB τ) a →
        GapEstimate μ ((F.P γ).a (k + 2)) (F.P γ).Cph (formD F q.par1 γ L e r (F.D L) y k) a
          ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg C P q 4000 0 L e j k) ∪
            QRCov.freeDec (formD F q.par1 γ L e r (F.D L) y k) e)

/-- Both canonical samples and interior erased samples use this implication. -/
theorem formal_of_gap (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    (hw : RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j)
    (hH : H = QPD4.hR (F3g Crec P q) γ ω L j) (y : coords e → ℝ)
    (h : FormalGap Crec P q γ L e r j y μ) : FormalStep Crec P q γ L e r j y := by
  intro t ht ht1 htest hop τ hτ a ha hnt
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hw.1 L j
  have hs := QFT2sClsBkIn.sinvZF_resg P q hL hA (Qiv e) (ofBox e y) (maskL e r)
    (decH_canonical hw hH) t hop
  exact support_of_gap (Z := formD (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L) y t)
    (a := a) (S := clip L (I1VCompose.tS τ)) (QFT2sClsBkIn.inBook_of_sinv hs a hnt)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (gapSource_form hL hw (by show 2 ≤ QPConstEx.aT 1; decide) ((F3g Crec P q).D L) y ht.le τ ha hnt)
    (h t ht ht1 htest hop τ hτ a ha)

/-- Canonical samples only. -/
def SampleGap (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) : Prop :=
  let q := QUConst.qStar
  let F := F3g C P q
  ∀ γ, F.InRange γ → ∀ L e r ω H μ j, RowWit F q.par1 γ L e r ω H μ j →
    QFTyIR3.CanonPrinW F q.par1 γ L e r ω H μ j → 0 < L →
    FormalGap C P q γ L e r j (QPT2Moment.sample (coords e) ω) μ

theorem sample_of_gap (h : SampleGap Crec P) : FormalSample Crec P := by
  intro γ hγ L e r ω H μ j hw hp hL
  exact formal_of_gap P QUConst.qStar hγ hw hp.1 _ (h γ hγ L e r ω H μ j hw hp hL)

end QATests
