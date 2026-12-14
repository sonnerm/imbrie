import imbrie.QAGaugeEntry
import imbrie.QUO2aRun
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QFEcFrz

/-! # Reducing the table envelopes to a scalar sum

The scalar recursion counts each assigned input with its unweighted
mass and carries that sum to the next step. It reads no column,
distance, sector or rate. The locality proof only follows tables
contained in the particular guard under consideration.
-/

set_option autoImplicit false
noncomputable section
open MBL Matrix PX PX.PW QUO2aRun I1RLDefs I1OpStep QFEcFrz

namespace QAGauge

section Raw

variable {L : ℕ}

def rawNext (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (m : Z.st.aIdx → ℝ) :
    (outR (stepDataT P Z R' bs tr) cn).st.aIdx → ℝ :=
  Sum.elim (fun j : {j // (stepDataT P Z R' bs tr).asgA j = none} => m j.1)
    (fun τ => mass P Z R' bs tr τ m)

def rawPass {P : PX.Params} {Y : GState L} (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (m : Y.st.aIdx → ℝ) : (FC.cpassC P Y π lng).st.aIdx → ℝ :=
  Sum.elim m (fun _ => 0)

def rawA (t : QUNv.TwoRun L) : ∀ j, (t.rA j).Y.st.aIdx → ℝ
  | 0 => fun _ => 0
  | j + 1 => rawNext t.W.P (t.zA j) (t.reg j) (t.bs j) (t.tA j) (t.cnj j)
      (rawPass (P := t.W.P) (t.πA j) (I1JPass.IsLongF t.W.P (t.rA j).Y.st) (rawA t j))

def rawZ (t : QUNv.TwoRun L) (j : ℕ) : (t.zA j).st.aIdx → ℝ :=
  rawPass (P := t.W.P) (t.πA j) (I1JPass.IsLongF t.W.P (t.rA j).Y.st) (rawA t j)

def LocalFloor (t : QUNv.TwoRun L) (V : Finset (Fin L)) (N : ℕ) : Prop :=
  ∀ j < N, ∀ τ : TIx L (t.bs j),
    aSupp (outR (stepDataT t.W.P (t.zA j) (t.reg j) (t.bs j) (t.tA j)) (t.cnj j))
      (Sum.inr τ) ⊆ V →
      FloorAt t.W.P (t.zA j) (t.reg j) (t.bs j) (t.tA j) (t.cnj j) τ

variable {κ : Type} {V : Finset (Fin L)} {W ε us : ℝ} {φ : κ → Fin L → ℝ}

def LocalBound (V : Finset (Fin L)) (W ε us : ℝ) (φ : κ → Fin L → ℝ) (Y : GState L)
    (tb : κ → Y.st.aIdx → ℝ) (m : Y.st.aIdx → ℝ) : Prop :=
  ∀ k i, aSupp Y i ⊆ V → tb k i ≤ QPS2.env W ε us (m i) 0 0 (QRS4C.sFloor (φ k) (aSupp Y i))

theorem LocalBound.pass {P : PX.Params} {Y : GState L} {tb : κ → Y.st.aIdx → ℝ} {m : Y.st.aIdx → ℝ}
    (h : LocalBound V W ε us φ Y tb m) (hW : 0 ≤ W) (hε : 0 < ε)
    (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) :
    LocalBound V W ε us φ (FC.cpassC P Y π lng) (ledgPass (P := P) π lng tb)
      (rawPass (P := P) π lng m) := by
  rintro k (i | i) hs
  · exact h k i hs
  · exact QPS2.env_nonneg hW hε.le _ _ _ _

theorem LocalBound.next (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    {tb : κ → Z.st.aIdx → ℝ} {m : Z.st.aIdx → ℝ}
    (h : LocalBound V W ε us φ Z tb m)
    (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (hf : ∀ τ : TIx L bs, aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V →
      FloorAt P Z R' bs tr cn τ) :
    LocalBound V W ε us φ (outR (stepDataT P Z R' bs tr) cn)
      (ledgNext P Z R' bs tr cn W ε us φ (stockC P Z R' bs tr) tb)
      (rawNext P Z R' bs tr cn m) := by
  rintro k (i | τ) hs
  · have hsub := QRS4C.aSupp_out_inl (P := P) (R' := R') (tr := tr) (cn := cn) i
    exact (h k i.1 (hsub.1.trans hs)).trans
      (QRS4C.env_anti hW hε.le hε1 hus 0 0 (QRS4C.sFloor_anti (φ k) hsub.1 hsub.2))
  · have ht := hf τ hs
    exact ledgNext_local P Z R' bs tr cn (k := k) (φ := φ) (tb := tb) (m := m)
      hW hε hε1 hus ht (fun i hi _ => h k i ((ht.1 i hi).2.trans hs))

theorem raw_bounds {t : QUNv.TwoRun L} {N : ℕ} (hf : LocalFloor t V N)
    (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (φ : κ → Fin L → ℝ) :
    LocalBound V W ε us φ (t.zA N) ((ledC t W ε us φ).z N) (rawZ t N) := by
  have ha : ∀ j ≤ N, LocalBound V W ε us φ (t.rA j).Y (ledA t W ε us φ j) (rawA t j) := by
    intro j
    induction j with
    | zero =>
      intro _ k i _
      rw [ledA]
      exact QPS2.env_nonneg hW hε.le _ _ _ _
    | succ j ih =>
      intro hj
      have hp := (ih (Nat.le_of_succ_le hj)).pass (P := t.W.P) hW hε
        (t.πA j) (I1JPass.IsLongF t.W.P (t.rA j).Y.st)
      exact hp.next t.W.P (t.zA j) (t.reg j) (t.bs j) (t.tA j) (t.cnj j)
        hW hε hε1 hus (hf _ hj)
  exact (ha N le_rfl).pass (P := t.W.P) hW hε (t.πA N) (I1JPass.IsLongF t.W.P (t.rA N).Y.st)

end Raw

end QAGauge
