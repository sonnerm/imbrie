import imbrie.QATailTagged
import imbrie.QATailRetirement
import imbrie.QUBxTree
import imbrie.QPT2Cover
import imbrie.QPBXTermsCRun

/-! # Every exposed word in the final ordinary ledger has an actual creation pass -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP QUBxTree QPT2Cover QPBXTC

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ} {K : Finset (Fin L)}
  {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i

inductive Born (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j c m : ℕ)
    (K : Finset (Fin L)) : AT → CEx L → Prop
  | ord {n} (hn : n < j) (w : Weak.Word (F.Pr γ ω) (St F γ ω L n)) :
    Born F γ ω L j c m K (wordT (F.Pr γ ω) (runTrees F γ ω L n) w)
      (cwordEx (F.Pr γ ω) n (texCAt F γ ω L n) w)
  | pend {n} (hn : n < j) (w : QWord (F.Pr γ ω) (St F γ ω L n))
      (h : c ≤ n → Clear K m (F.runAt γ ω L n).1 w.seed) :
    Born F γ ω L j c m K (qwordT (F.Pr γ ω) (runTrees F γ ω L n) w)
      (qExpr (F.Pr γ ω) n (texCAt F γ ω L n) w)
  | zero {n} (hn : n < j) (z : ZWord (F.Pr γ ω) (St F γ ω L n)) :
    Born F γ ω L j c m K (zwordT (F.Pr γ ω) (runTrees F γ ω L n) z)
      (zExpr (F.Pr γ ω) n (texCAt F γ ω L n) z)

variable {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
  (hf : CapFail F γ L ω j i t)
  (hnp : ¬ QRM7.psProj F γ L ω j i t τ σ)
  (hin : ∀ y ∈ K, Inside (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))
    (QRM7.repF F γ L ω j i) σ y)

include h hf hnp hin

theorem history {m : ℕ} (hm : m ≤ (F.Pr γ ω).a (σ.clock+2)) : ∀ n, n ≤ j →
    TFInv K m (σ.clock ≤ n) (Born F γ ω L j σ.clock m K)
      (runTrees F γ ω L n) (texCAt F γ ω L n)
    := by
  intro n
  induction n with
  | zero => exact fun _ => tf_start _
  | succ n ih =>
    intro hn
    have v : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
    have ha := ih (Nat.le_of_succ_le hn)
    have hw : Formation (F.Pr γ ω) n (runTrees F γ ω L n) (texCAt F γ ω L n) K m
        (σ.clock ≤ n) (Born F γ ω L j σ.clock m K) :=
      ⟨fun w => .ord hn w, fun w hc => .pend hn w hc, fun z => .zero hn z⟩
    have hg := safeZ_isGated (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) v.a_mono
      (F.runAt γ ω L n).1 (F.runAt γ ω L n).2
    exact tf_step _ hg (fun hc => retired h hf hnp hin hn hc
      (hm.trans (v.a_mono.monotone (Nat.add_le_add_right hc 2))))
      (fun hc => Nat.le_succ_of_le hc) (tf_pass _ _ _ _ hw ha)

theorem root {m : ℕ} (hm : m ≤ (F.Pr γ ω).a (σ.clock+2)) :
    TF (Born F γ ω L j σ.clock m K) T₀ (QPBXTCLink.rootE F γ L ω j i) :=
  (history h hf hnp hin hm j le_rfl).ord i

end QATail.Seed
