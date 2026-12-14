import imbrie.QATestsTwin
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QATestsPersist

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.PW PX.RS PX.FC
open I1OpRun I1OpStep QPRun QPT1Def QPT1Price QPRLT1
open QRCLS (Wp)

variable {L : ℕ} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


/-- A pending copy uses the same base. The origin need only be contained
in the target origin, ensuring retirement no later than required. -/
def PendingOn (Z : GState L) (I : Finset (Fin L)) (d : ℕ) (B : Finset (Fin Z.st.part.n)) : Prop :=
  ∃ q : Z.st.pend.idx, (Z.st.pend.entry q).grade = d ∧ (Z.st.pend.entry q).base = B ∧
    Z.geo.live (Z.orig q) = true ∧ (Z.ori q).I ⊆ I

def OrdinaryOn (Z : GState L) (d : ℕ) (B : Finset (Fin Z.st.part.n)) : Prop :=
  ∃ i : Z.st.ord.idx, (Z.st.ord.entry i).grade = d ∧ (Z.st.ord.entry i).book = B

def Available (Z : GState L) (I : Finset (Fin L)) (d : ℕ) (B : Finset (Fin Z.st.part.n)) : Prop :=
  PendingOn Z I d B ∨ OrdinaryOn Z d B

/-- A pending entry or its already released ordinary copy survives
any weak pass for which its price is above the selection band. -/
theorem available_pass (P : PX.Params) (Z : GState L)
    (π : I1WPass.Prim Z.st) (lng : Z.st.ord.idx → Prop)
    {I : Finset (Fin L)} {d : ℕ} {B : Finset (Fin Z.st.part.n)}
    (hd : P.b Z.st.k ≤ d) (h : Available Z I d B) :
    Available (FC.cpassC P Z π lng) I d B := by
  rcases h with ⟨q,hg,hb,hl,hi⟩ | ⟨i,hg,hb⟩
  · exact Or.inl ⟨Sum.inl (Sum.inl q),hg,hb,hl,hi⟩
  · have hn : i ∉ Weak.sel P Z.st :=
      fun h => not_lt_of_ge (hd.trans_eq hg.symm) (WeakA.mem_selSet_of_mem_sel P h).2
    exact Or.inr ⟨Sum.inl ⟨i,hn⟩,hg,hb⟩

/-- At a strong step the base is rebooked exactly. If the core covers
the whole target origin, the copy is now certainly ordinary. -/
theorem available_strong (P : PX.Params) (D : Diag L) (Z : GState L) (R : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv))
    {I : Finset (Fin L)} {d : ℕ} {B : Finset (Fin Z.st.part.n)}
    (hd : P.b Z.st.k ≤ d) (h : Available Z I d B) :
    let g := stepData P D Z R bs
    let B' := Z.st.part.rebook g.part B
    Available g.out I d B' ∧ ((∃ τ : TIx L bs, I ⊆ clip L (tC τ)) → OrdinaryOn g.out d B') := by
  intro g B'
  suffices (PendingOn g.out I d B' ∧ ¬ ∃ τ : TIx L bs, I ⊆ clip L (tC τ)) ∨
      OrdinaryOn g.out d B' by
    rcases this with ⟨ha,hb⟩ | h'
    · exact ⟨Or.inl ha,fun h => False.elim (hb h)⟩
    · exact ⟨Or.inr h',fun _ => h'⟩
  rcases h with ⟨q,hg,hb,hl,hi⟩ | ⟨i,hg,hb⟩
  · have hp := hd.trans_eq hg.symm
    have hn : g.asgQ q = none := by
      change (if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose h)
        else none) = none
      rw [dite_eq_right_iff]
      rintro ⟨τ,hτ⟩
      exact False.elim (not_lt_of_ge hp hτ.1)
    have he : g.rel q = sRet Z bs (Z.orig q) := by
      change (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = _
      simp [hp]
    cases hr : sRet Z bs (Z.orig q) with
    | false =>
      have hv : g.out.geo.live (g.out.orig ⟨q,hn,he.trans hr⟩) = true := by
        change (Z.geo.live (Z.orig q) && !sRet Z bs (Z.orig q)) = true
        rw [hl,hr]
        rfl
      refine Or.inl ⟨⟨⟨q,hn,he.trans hr⟩,hg,congrArg (Z.st.part.rebook g.part) hb,hv,hi⟩,?_⟩
      rintro ⟨τ,hτ⟩
      have hh : sRet Z bs (Z.orig q) = true := decide_eq_true ⟨hl,τ,hi.trans hτ⟩
      exact Bool.false_ne_true (hr.symm.trans hh)
    | true =>
      exact Or.inr ⟨Sum.inr ⟨q,hn,he.trans hr⟩,hg,congrArg (Z.st.part.rebook g.part) hb⟩
  · exact Or.inr ⟨Sum.inl i,hg,congrArg (Z.st.part.rebook g.part) hb⟩


/-- Advancing by one full clock. The initial partition is arbitrary. -/
theorem available_next (hw : RowWit F par' γ L e r ω H μ j)
    {X : Partition L} {B : Finset (Fin X.n)} {I : Finset (Fin L)} {d : ℕ}
    (hd : (F.P γ).a (s+2) ≤ d)
    (h : Available (Wp F par' γ L ω μ H s) I d
      (X.rebook (runT F par' γ L ω μ H s).Y.st.part B)) :
    let Y := (runT F par' γ L ω μ H (s+1)).Y
    Available Y I d (X.rebook Y.st.part B) ∧
      ((∃ τ : TIx L (birthsAt H s), I ⊆ clip L (tC τ)) → OrdinaryOn Y d (X.rebook Y.st.part B)) := by
  have hk : (Wp F par' γ L ω μ H s).st.k = s+1 := (QRCLS.runT_kF hw s).1
  have hb : (F.Pr γ ω).b (Wp F par' γ L ω μ H s).st.k ≤ d := by rw [hk]; exact hd
  let V := runT F par' γ L ω μ H s
  let R := cc (commitBs (cfg (WT F par' γ ω).par V.Y.st.k) V.F (birthsAt H s))
  have h' := available_strong (F.Pr γ ω) (F.D L) (Wp F par' γ L ω μ H s) R (birthsAt H s) hb h
  have he := rebook_trans X (witness_refines_succ hw s) B
  intro Y
  rw [← he]
  exact h'

theorem available_to_pass (hw : RowWit F par' γ L e r ω H μ j)
    {I : Finset (Fin L)} {d : ℕ} {B : Finset (Fin (runT F par' γ L ω μ H s).Y.st.part.n)}
    (hd : (F.P γ).a (s+2) ≤ d)
    (h : Available (runT F par' γ L ω μ H s).Y I d B) :
    Available (Wp F par' γ L ω μ H s) I d B := by
  let V := runT F par' γ L ω μ H s
  let P := F.Pr γ ω
  refine available_pass P V.Y (I1WTRun.compPrimT par' P V.F V.gt V.Y.st)
    (I1JPass.IsLongF P V.Y.st) ?_ h
  rw [show V.Y.st.k = s+1 from (QRCLS.runT_kF hw s).1]
  exact hd

/-- Every local commitment also occurs in the witness. -/
theorem same_core (hw : RowWit F par' γ L e r ω H μ j)
    (τ : TIx L (birthsAt (decH r.1) s)) :
    ∃ τ' : TIx L (birthsAt H s), tC τ' = tC τ := by
  obtain ⟨i,hi⟩ := List.get_of_mem (QUGCdReg.births_decH hw (List.get_mem (birthsAt (decH r.1) s) τ.1))
  have hn : (clip L ((birthsAt H s).get i).2.1).Nonempty := by rw [hi]; exact τ.2
  exact ⟨⟨i,hn⟩,congrArg Prod.fst hi⟩

/-- A high pending record at any earlier pass needs only one witness
copy at the desired grade. It stays pending or becomes an ordinary
record, and is certainly ordinary after the local retirement. -/
theorem ordinary_at_retirement (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (hst : s ≤ t)
    {X : Partition L} {B : Finset (Fin X.n)} {I : Finset (Fin L)} {d : ℕ}
    (hd : (F.P γ).a (t+2) ≤ d) (τ : TIx L (birthsAt (decH r.1) t)) (hi : I ⊆ clip L (tC τ))
    (h : Available (Wp F par' γ L ω μ H s) I d
      (X.rebook (runT F par' γ L ω μ H s).Y.st.part B)) :
    OrdinaryOn (runT F par' γ L ω μ H (t+1)).Y d
      (X.rebook (runT F par' γ L ω μ H (t+1)).Y.st.part B) := by
  obtain ⟨τ',he⟩ := same_core hw τ
  have ha : ∀ n, s ≤ n → (F.P γ).a (n+2) ≤ d →
      Available (Wp F par' γ L ω μ H n) I d (X.rebook (runT F par' γ L ω μ H n).Y.st.part B) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => h
    | succ n _ ih =>
      intro hb
      have hbn := (hL.valid.a_mono (by omega : n+2 < n+1+2)).le.trans hb
      exact available_to_pass hw hb (available_next hw hbn (ih hbn)).1
  exact (available_next hw hd (ha t hst hd)).2 ⟨τ',by rw [he]; exact hi⟩

end QATests
