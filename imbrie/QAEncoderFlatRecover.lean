import imbrie.QREBRotCAsm
import imbrie.QREBRotCSp
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXR1

/-! Row recovery from a sound expression. The proof of
`recRowsPC_root` only uses soundness of the expression. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cat QPT2Code QPBXR1

namespace QAEncoder.Flat

section Rec

theorem recover (pw : QREBRot.Wr) (hW : QREBRotC.WrOK pw) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (_t : ShellIx (QPT2Cover.St F γ ω L j).aIdx)
    (cells : QPCodex.CellRule.Cells L) (keep : QPBXT.SInfo L → KRow → Bool) (piv : PX.FH.BirthRec → Bool)
    (τ : QPBXTC.CLEx L) (hl : LOK τ.toL) :
    (QPBX.keptRows F γ L ω j i
        (QREBRotC.toTermPC pw cells (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep
          (CD.lo (QPT2Cover.key F γ ω L j i) + 1) piv τ.toL)).Perm
      (QPBXT.keptRowsOf (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep τ.toL) := by
  set plusAt := QPBXT.plusRun F γ ω L with hplus
  set val := QPT2RL.actRow F γ L ω with hval
  set e := QPT2Cover.key F γ ω L j i with he
  set q := CD.lo e + 1 with hq
  set H := locHist F γ L ω j e with hH
  set b := maskBits (F.n γ).τ0 ω q (mQ e) with hb
  set U := QPBXEncF.usubF τ.toL with hU
  set g := QREBRot.guideQ cells plusAt val keep q τ.toL with hg
  let T : Term := QREBRotC.toTermPC pw cells plusAt val keep q piv τ.toL
  have hprog : prog F γ L ω j e T = ([QPT2Cat.Op.push] ++ histOps T.piv q H ++ [QPT2Cat.Op.pop, QPT2Cat.Op.mask b]) ++
      compile T.flow := rfl
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [QPT2Cat.Op.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps T.piv H q s0 rfl
  have hr1 : s1.rows = [] := (rows_histOps T.piv H q s0 s1 h1).trans rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [QPT2Cat.Op.pop, QPT2Cat.Op.mask b] s1 = some s2 := by
    simp only [execOps, step, k1, Option.bind_fun_some, Option.bind_some, s2, s0]
  obtain ⟨X1, X2, hXp, hk1, hk2⟩ := QREBRotC.flPC_spec pw (QREBRotC.rfC cells U) hW plusAt val keep U g τ.toL hl [] q
    (fun _ => false) (fun _ _ => rfl)
  let fl := QREBRotC.flPC pw (QREBRotC.rfC cells U) plusAt val keep U g τ.toL [] q (fun _ => false)
  have hk : FSpec (fl.1 ++ QPBXLab.revL fl.2.1) (q + 0) (fun _ => false) (fun _ => false) (X1 ++ X2) := by
    rw [add_zero]; exact FSpec_append hk1 hk2
  have hn := FSpec_node 0 _ [] q (fun _ => false) _ _ [] hk (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word (fl.1 ++ QPBXLab.revL fl.2.1) []] = compile T.flow := by
      simp only [compileL, hU, hg, List.append_nil, QREBRotC.toTermPC, T, fl]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa only [List.append_nil, List.nil_append] using hXp

end Rec

end QAEncoder.Flat
