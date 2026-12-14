import imbrie.QATailProvenance

/-! # Actual generators of exposed words, in their original order -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {K : Finset (Fin L)} {ω : Disorder} {j : ℕ}

def Head (g : QUBxTree.Gen) (t : QUBxTree.AT) := QUBxTree.AT.gcons g.d g.iv g.x g.pr g.cs t

theorem select_gen {l : List QUBxTree.Gen} (k : Fin l.length) :
    ∃ t, QUY1Tree.sub (QUBxTree.gChain l) (List.replicate k.val 2) = some (Head (l.get k) t) := by
  induction l with
  | nil => exact k.elim0
  | cons g l ih =>
    cases k with
    | mk n hn =>
      cases n with
      | zero => exact ⟨_,rfl⟩
      | succ n =>
        rw [List.replicate_succ]
        exact ih ⟨n,Nat.lt_of_succ_lt_succ hn⟩

theorem at_gen {Y : GState L} {P : Params} (T : QUBxTree.Trees Y) {b : ℕ}
    (w : Fin b → Weak.AccIx P Y.st) (k : Fin b) :
    ∃ t, QUY1Tree.sub (QUBxTree.gensOf P T w) (List.replicate k.val 2) =
      some (Head (QUBxTree.genOf P T (w k)) t) := by
  unfold QUBxTree.gensOf
  rw [List.map_ofFn]
  simpa using select_gen (l := List.ofFn (QUBxTree.genOf P T ∘ w)) ⟨k.val,by simp⟩

def Gens (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    QUBxTree.AT → QPBXTC.CEx L → Prop
  | .word d _ _ _ _ gs, .word _ _ _ sh =>
      ∀ r, ∃ n < j, d = n+1 ∧ ∃ a : Weak.AccIx (F.Pr γ ω) (QPT2Cover.St F γ ω L n),
        sh r = QPBXTC.cshellEx (F.Pr γ ω) n (QPBXTC.texCAt F γ ω L n) a ∧
        ∃ t, QUY1Tree.sub gs (List.replicate r.val 2) =
          some (Head (QUBxTree.genOf (F.Pr γ ω) (QUBxTree.runTrees F γ ω L n) a) t)
  | _, _ => True

theorem Born.gens {m c : ℕ} {t : QUBxTree.AT} {e : QPBXTC.CEx L}
    (hw : Born F γ ω L j c m K t e) : Gens F γ ω L j t e := by
  have hk : ∀ n, (QPT2Cover.St F γ ω L n).k = n+1 := by
    intro n
    rw [Nat.add_comm]
    exact runStW_clock _ _ _ _ _ _ n
  cases hw with
  | @ord n hn w =>
    exact fun r => ⟨n,hn,hk n,w.2.1.2 r,rfl,at_gen _ _ r⟩
  | @pend n hn w _ =>
    exact fun r => ⟨n,hn,hk n,w.shells r,rfl,at_gen _ _ r⟩
  | @zero n hn z =>
    exact fun r => ⟨n,hn,hk n,z.shells r,rfl,at_gen _ _ r⟩

end QATail.Seed
