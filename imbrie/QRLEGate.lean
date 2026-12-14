import imbrie.QRLE
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QUO2aRun

/-! # QRLEGate · `LocGateStmt`: the gates after the births of a clock agree on `K1` -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRLE
open I1RLDefs I1WRun QUO2aRun

variable {L : ℕ}

/-- The fold of `setGates`, generalized over the initial maps. -/
theorem gateFold {W W' : WPar} {ω ω' : Disorder} {o : ℤ} {Z Z' : GState L} (K1 : Finset (Fin L))
    (l : List Trip)
    (hq : ∀ q ∈ l, (clip L q.2.1 ∩ K1).Nonempty → birthGate W' ω' o Z' q = birthGate W ω o Z q) :
    ∀ (g g' : PP.Iv → ℝ × ℝ), GtEq K1 g g' →
      GtEq K1 (l.foldl (fun g q => Function.update g q.2.1 (birthGate W ω o Z q)) g)
        (l.foldl (fun g q => Function.update g q.2.1 (birthGate W' ω' o Z' q)) g')
  := by
    induction l with
    | nil => intro g g' h; exact h
    | cons q l ih =>
    intro g g' h
    refine ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) _ _ ?_
    intro B hB
    by_cases hBq : B = q.2.1
    · subst hBq
      simp only [Function.update_self]
      exact hq q (List.mem_cons_self ..) hB
    · simp only [Function.update_of_ne hBq]
      exact h B hB

theorem locGate : LocGateStmt := by
  intro L W W' ω ω' o Z Z' g g' bs K K1 Kv hW hK1 hLoc hg hbs
  unfold setGates
  refine gateFold K1 bs ?_ g g' (gtEq_mono hg hK1)
  intro q hqm hqne
  obtain ⟨hA, hA', hKv, hrad⟩ := hbs q hqm hqne
  obtain ⟨e, hv⟩ := hLoc
  have hk : Z'.st.k = Z.st.k := e.k_eq
  have hP := hW.P
  have hε : W'.P.ε = W.P.ε := by
    have h := congrArg (fun Q : PX.Params => Q.ε) hP
    exact h
  have ha : W'.P.a = W.P.a := by
    have h := congrArg (fun Q : PX.Params => Q.a) hP
    exact h
  have hb : W'.P.b Z'.st.k = W.P.b Z.st.k := QPGLoc.b_eq_of ha hk
  have hO : birthOp W'.P Z' q.1 q.2.1 = birthOp W.P Z q.1 q.2.1 :=
    QPGLoc.birthOp_eq e hv hb (QPRLV2.AsgIn.mono hA hKv) (QPRLV2.AsgIn.mono hA' hKv)
  have hg : gB W' ω' o L Z'.st.k q.2.2 = gB W ω o L Z.st.k q.2.2 := by
    unfold gB
    rw [← hrad, hk, hW.bp, hε, ha]
  unfold birthGate
  rw [hO, hg, hW.ϑ]
