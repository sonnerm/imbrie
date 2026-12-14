import imbrie.QPD7Gauge
import imbrie.QUO2aRun
import imbrie.I1OpStep

/-! # Locality of a moved birth from locality of assigned non-tables

Existing tables enter on their old guards. Assigned pending records
enter on the quantum block by the base containment clause. This leaves
only the support of assigned bare and positive atoms to be checked.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUO2aRun I1OpStep
namespace QAGauge
variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {P : Params} {bs : List Trip}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

def AssignedNear (Z : GState L) (bs : List Trip) : Prop :=
  ∀ (τ : TIx L bs) (j : Z.st.aIdx), AsgAtom Z (tB τ) j → ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom j).op

def PendingInside (P : Params) (Z : GState L) (bs : List Trip) : Prop :=
  ∀ (τ : TIx L bs) (q : Z.st.pend.idx), AsgPend P Z (tC τ) q →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (tB τ)

def CurrentTables (Z : GState L) (F : PP.Reg) : Prop :=
  ∀ j K r, (Z.st.atom j).kind = .table K r → ∃ Pc ∈ F.cores, clip L Pc.iv = K

theorem assigned_A {τ : TIx L bs} {j : Z.st.aIdx} (h : (stepDataT P Z R bs t).asgA j = some τ) :
    AsgAtom Z (tB τ) j := by
  change (if h : ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j then some (Classical.choose h) else none) = _ at h
  split_ifs at h with hex
  · have he := Option.some.inj h
    subst τ
    exact Classical.choose_spec hex

theorem assigned_Q {τ : TIx L bs} {q : Z.st.pend.idx} (h : (stepDataT P Z R bs t).asgQ q = some τ) :
    AsgPend P Z (tC τ) q := by
  change (if h : ∃ τ' : TIx L bs, AsgPend P Z (tC τ') q then some (Classical.choose h) else none) = _ at h
  split_ifs at h with hex
  · have he := Option.some.inj h
    subst τ
    exact Classical.choose_spec hex

def ControlledAt (bs : List Trip) (t : Fin bs.length → unitaryGroup (Config L) ℂ) : Prop :=
  ∀ τ : TIx L bs, ∀ (d : Op L) (S : Finset (Fin L)), d.IsDiag → MFI.SupportedOn S d →
    Disjoint S (clip L (tB τ)) → Commute (t τ.1 : Op L) d

theorem tall_commute (hc : ControlledAt bs t) (P : Params) (Z : GState L) (R : PP.Reg)
    {d : Op L} {S : Finset (Fin L)} (hd : d.IsDiag) (hs : MFI.SupportedOn S d)
    (hoff : ∀ τ : TIx L bs, Disjoint S (clip L (tB τ))) :
    Commute d ((stepDataT P Z R bs t).Tall : Op L) := by
  symm
  unfold StrongData.Tall BHComponents.gates
  rw [I1VFrame.coe_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
  show Commute ((stepDataT P Z R bs t).T c' : Op L) d
  rw [QPD7.T_eqT P Z R bs t c']
  split_ifs with hex
  · exact hc _ d S hd hs (hoff _)
  · exact Commute.one_left _

end QAGauge
