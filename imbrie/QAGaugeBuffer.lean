import imbrie.QAGaugeResidual
import imbrie.I1MSupp
import imbrie.I1WPass
import imbrie.GFSP2Pass
import imbrie.QAGaugeSplitComm

/-! # The bare buffer without support assumptions

These commutation facts use neither the location of positive atoms
nor that of tables. They allow the pass to work with a shrinking
zone around the observed labels.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW I1MSupp Finset GF.SP2
open I1WPass (Prim)

namespace QAGauge
variable {L : ℕ} {X : State L}

structure Buffer (X : State L) : Prop where
  bare : ∀ j src, (X.atom j).kind = .bare src → MFI.SupportedOn (bareSites src) (X.atom j).op ∧
    bareSites src ⊆ X.part.phys (X.atom j).book
  j5o : ∀ j src i, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book → Commute (X.atom j).op (X.ord.entry i).op
  j5p : ∀ j src q, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.pend.entry q).base → Commute (X.atom j).op (X.pend.entry q).op

  diag : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag
  commute : ∀ j src, (X.atom j).kind = .bare src → ∀ a, Commute (X.atom j).op (X.atom a).op


theorem SupportND.buffer (h : SupportND X) : Buffer X :=
  ⟨h.bare,h.j5o,h.j5p,h.diag,h.commute⟩

structure BPrim (X : State L) (π : Prim X) : Prop where
  A_comm : ∀ i t (d : Op L), d.IsDiag → ShellA.EC d (Weak.goff X i) → Commute d (π.A i t)
  gd_comm : ∀ j src, (X.atom j).kind = .bare src → ∀ i, Commute (X.atom j).op (π.gd i)

structure BFrame (Y : GState L) (F : PP.Reg) : Prop where
  buf : Buffer Y.st
  frame : ∀ j src, (Y.st.atom j).kind = .bare src → Commute (Y.st.atom j).op (Y.st.S : Op L)
  off : ∀ j src, (Y.st.atom j).kind = .bare src → ∀ Pc ∈ F.cores, Disjoint (bareSites src) (PX.RS.clip L Pc.iv)

theorem BFrame.prim {Y : GState L} {F : PP.Reg} (h : BFrame Y F) (par : I1FRun.Params)
    (P : Params) (gt : PP.Iv → ℝ × ℝ) : BPrim Y.st (I1WTRun.compPrimT par P F gt Y.st) :=
  ⟨fun i t _ hd he => I1MSupp.commute_shellS P _ i t hd he,
    fun j src hk _ => split_commute par (h.buf.diag j src hk) (h.buf.bare j src hk).1 (h.frame j src hk)
      (h.buf.commute j src hk) (h.off j src hk) _⟩

section Words
variable (P : Params) (π : Prim X) (lng : X.ord.idx → Prop)

theorem nest_comm_buf (hπ : BPrim X π) {d : Op L} (hd : d.IsDiag) {m : ℕ}
    (w : Fin m → FC.AccIx P X π lng)
    (hEC : ∀ i, ShellA.EC d (Weak.goff X (w i).1.1)) (F₀ : Op L) (hF : Commute d F₀) :
    Commute d (FC.nest P X π lng F₀ w) := by
  unfold FC.nest
  have key : ∀ (l : List (FC.AccIx P X π lng)),
      (∀ x ∈ l, ShellA.EC d (Weak.goff X x.1.1)) → ∀ F : Op L, Commute d F →
      Commute d (l.foldl (fun Y t => comm (I1WPass.Ahat P X π t.1.1 t.1.2) Y) F) := by
    intro l
    induction l with
    | nil => intro _ F hF; exact hF
    | cons t l ih =>
      intro hl F hF
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
        (WeakB.commute_comm ((hπ.A_comm t.1.1 t.1.2 d hd (hl t List.mem_cons_self)).smul_right _) hF)
  refine key _ ?_ _ hF
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ht
  exact hEC i

theorem R_buf (hπ : BPrim X π) (h : Buffer X) {i : X.ord.idx} {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hk : (X.atom j).kind = .bare src)
    (hF : Commute (X.atom j).op (X.ord.entry i).op) : Commute (X.atom j).op (FC.R P X π lng i) := by
  unfold FC.R
  split_ifs
  · exact hF
  · refine Commute.add_right (hF.sub_right (hπ.gd_comm j src hk i)) ?_
    refine WeakB.commute_comm ?_ (Commute.sum_right _ _ _ (fun a _ => h.commute j src hk a))
    refine Commute.sum_right _ _ _ fun t _ => ?_
    exact (hπ.A_comm i t _ (h.diag j src hk) (EC_of_comm (h.diag j src hk) hF)).smul_right _

theorem seed_buf (hπ : BPrim X π) (h : Buffer X) (s : FC.Seed P X π lng) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (FC.sBook P X π lng s)) :
    Commute (X.atom j).op (FC.sOp P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hout' : ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book := fun hs =>
    hout (hs.trans (X.part.phys_mono (sBook_subC P π lng ⟨(i, κ), hv⟩)))
  have hF := h.j5o j src i hj hout'
  cases κ
  · exact hF
  · exact hπ.gd_comm j src hj i
  · exact hF.sub_right (hπ.gd_comm j src hj i)
  · exact R_buf P π lng hπ h hj hF
  · exact hF

theorem shells_EC_buf (h : Buffer X) {m : ℕ} (ws : Fin m → FC.AccIx P X π lng)
    {K : Finset (Fin X.part.n)} {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆
      X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2)) :
    ∀ i, ShellA.EC (X.atom j).op (Weak.goff X (ws i).1.1) := by
  intro i
  refine EC_of_comm (h.diag j src hj) (h.j5o j src _ hj fun hs => hout (hs.trans ?_))
  refine X.part.phys_mono ((I1MSupp.book_sub_tBook X _ (ws i).1.2).trans ?_)
  exact subset_union_right.trans' (subset_biUnion_of_mem
    (fun i => Weak.tBook X (ws i).1.1 (ws i).1.2) (mem_univ i))

theorem word_buf (hπ : BPrim X π) (h : Buffer X) (w : FC.Word P X π lng) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (FC.wBook P X π lng w)) :
    Commute (X.atom j).op (FC.wOp P X π lng w) := by
  have hs : ¬ bareSites src ⊆ X.part.phys (FC.sBook P X π lng w.2.1.1) := fun hs =>
    hout (hs.trans (X.part.phys_mono subset_union_left))
  exact (nest_comm_buf P π lng hπ (h.diag j src hj) w.2.1.2 (shells_EC_buf P π lng h w.2.1.2 hj hout) _
    (seed_buf P π lng hπ h w.2.1.1 hj hs)).smul_right _


theorem Buffer.pass (hπ : BPrim X π) (h : Buffer X) : Buffer (FC.wstateZ P X π lng) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | ⟨i, hi⟩) src hk
    · exact h.bare j src hk
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src i hk hout
    · rcases i with i | w
      · exact h.j5o j src i.1 hk hout
      · exact word_buf P π lng hπ h w.1 hk hout
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src q hk hout
    · rcases q with (q | i | w | w) | z
      · exact h.j5p j src q hk hout
      · exact R_buf P π lng hπ h hk (h.j5o j src i.1 hk fun hs =>
          hout (hs.trans (X.part.phys_mono (book_sub_base' X i.1))))
      · exact word_buf P π lng hπ h w.1 hk hout
      · exact (nest_comm_buf P π lng hπ (h.diag j src hk) w.2.1.2 (shells_EC_buf P π lng h w.2.1.2 hk hout) _
          (h.j5p j src w.2.1.1 hk fun hs =>
            hout (hs.trans (X.part.phys_mono subset_union_left)))).smul_right _
      · exact (nest_comm_buf P π lng hπ (h.diag j src hk) z.2.1.2 (shells_EC_buf P π lng h z.2.1.2 hk hout) _
          (R_buf P π lng hπ h hk (h.j5o j src z.2.1.1.1 hk fun hs => hout (hs.trans
            (X.part.phys_mono ((book_sub_base' X z.2.1.1.1).trans subset_union_left)))))).smul_right _
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | i) src hk
    · exact h.diag j src hk
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | i) src hk
    · rintro (a|b)
      · exact h.commute j src hk a
      · exact hπ.gd_comm j src hk b.1
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk

end Words

theorem BFrame.pass {Y : GState L} {F : PP.Reg} (h : BFrame Y F) (P : Params) (π : Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (hπ : BPrim Y.st π) : BFrame (FC.cpassC P Y π lng) F := by
  refine ⟨Buffer.pass P π lng hπ h.buf,?_,?_⟩
  · rintro (j|i) src hk
    · exact h.frame j src hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk
  · rintro (j|i) src hk
    · exact h.off j src hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk

end QAGauge
