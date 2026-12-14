import imbrie.QAShellAverage
import imbrie.QAShellCombined
import imbrie.QAShellPartners
import imbrie.QAShellCrowdPair

/-! # Simultaneous price and absolute estimate before the gate comparison -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW

namespace QAShell
variable {L : ℕ} {κ : Type} {W : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {P P' : Params} {Y Z : GState L} (C : QUNv.PCtx P P' Y Z)

def Accepted (P : Params) (Y : GState L) (W : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) (x g : ℝ) : Prop :=
  (Weak.Crowded P Y.st a.1.1 →
    x ≤ rate P.ε (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) / 1024) ∧
  QAGauge.testDiff P Y a x ≤ 2 * (g + ticket P Y W S φ dv a)

def active (P : Params) (Y : GState L) (W : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) :=
  effect W P.ε S φ dv (QULocNF.tgN P Y.st (QUNv.lF P Y) a) (Y.st.ord.entry a.1.1).anchor

structure Input (P P' : Params) (Y Z : GState L) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)
    (W : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) : Prop where
  both : Both P e a.1.1 a.1.2
  pair : ∃ R D, Width (Weak.win P Y.st a.1.1) (Weak.win P' Z.st (QUNear.eoU e a.1.1)) R D ∧
    Local P e a.1.1 a.1.2 (active P Y W S φ dv a) R D
  supp : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry a.1.1).book) (Y.st.ord.entry a.1.1).op
  supp' : MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry (QUNear.eoU e a.1.1)).book)
    (Z.st.ord.entry (QUNear.eoU e a.1.1)).op

theorem observed (h : Tiny P.ε) (hP : P.Valid) (h4 : J4 P Y.st)
    (hmeta : P = {QPConstEx.PT P.ε with rq := P.rq})
    (hχ' : P'.χ = P.χ) (hp : Z.st.part = Y.st.part)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (cs' : I1WPrim.Units L) (hd' : cs'.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg' : ∀ c ∈ cs', 0 ≤ c.2 ∧ c.2 ≤ 1)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hn : 1 ≤ (Y.st.ord.entry a.1.1).grade)
    (u : Input P P' Y Z C.e W S φ dv a) :
    Accepted P Y W S φ dv a
      ‖I1WPrim.shellS P' cs' Z.st (QUNv.eAccU C a).1.1 (QUNv.eAccU C a).1.2 - I1WPrim.shellS P cs Y.st a.1.1 a.1.2‖
      ‖I1WPrim.shellS P cs' Y.st a.1.1 a.1.2 - I1WPrim.shellS P cs Y.st a.1.1 a.1.2‖ := by
  have hχ : P.χ = Birth.Stage.Cutoff.witness := congrArg Params.χ hmeta
  have hB : P.B = 162 := congrArg Params.B hmeta
  have haux : P.δaux = QPConstEx.δT := congrArg Params.δaux hmeta
  obtain ⟨R,D,hw,hl⟩ := u.pair
  have hc : Weak.Crowded P Y.st a.1.1 →
      ‖I1WPrim.shellS P' cs' Z.st (QUNv.eAccU C a).1.1 (QUNv.eAccU C a).1.2 - I1WPrim.shellS P cs Y.st a.1.1 a.1.2‖ ≤
        rate P.ε (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) / 1024 := by
    intro hcc
    have hq := Weak.reset_le_floor P Y.st hP hcc (h4.ord a.1.1)
    have hβ : P.β = 39/40 := congrArg Params.β hmeta
    rw [hβ] at hq
    have hq' := (Nat.cast_le (α := ℝ) |>.mpr hq).trans (Nat.floor_le (by positivity))
    exact crowd_pair C h hP haux a hn hq' cs hd hg cs' hd' hg' hχ hχ' hw
      (fun k hk => hl.width k (by omega)) u.both.1.1 u.both.1.2
      (fun k hk => (u.both.2 k hk).1) (fun k hk => (u.both.2 k hk).2)
  constructor
  · exact hc
  have hh := average C hχ' hp cs' hd' hg' a hw u.supp u.supp'
  have hx := (norm_sub_le_norm_sub_add_norm_sub
    (I1WPrim.shellS P' cs' Z.st (QUNv.eAccU C a).1.1 (QUNv.eAccU C a).1.2)
    (I1WPrim.shellS P cs' Y.st a.1.1 a.1.2) (I1WPrim.shellS P cs Y.st a.1.1 a.1.2)).trans
    (add_le_add hh le_rfl)
  rw [add_comm] at hx
  exact hl.combined h hP h4 hB hχ haux a hn hx (norm_nonneg _) (norm_nonneg _) hc

end QAShell
