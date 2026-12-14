import imbrie.BlockStageGrades

/-! Ordinary states retain reopenable regular and per-origin tails at a variable horizon. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.ScaleRun
open Prefix RegularRun BlockStage
open Birth.Stage (Cutoff Numerics hardMask)
variable {L N : ℕ}

structure Archive (L N : ℕ) where
  state : State L N
  packets : List (Packet L N)
  agree : packets.map Packet.forget = state.pending
  indexed : Indexed state.tail
  originsIndexed : ∀ p ∈ packets, Indexed p.tail
  diag : ∀ x ∈ state.diagonal, x.value.IsDiag

def start (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N j : ℕ) : Archive L N :=
  let mask := hardMask n.τ0 ω
  let h := prefix_indexed (L := L) (N := N) χ n mask γ ω o j
  ⟨Prefix.run χ n N mask γ ω o L j, RegularRun.packets χ n N mask γ ω o L j,
    packets_agree ..,h.1,h.2,fun x hx => (run_diagonal χ n N mask γ ω o L j x hx).1⟩

def exposePacket (M : ℕ) (p : Packet L N) (h : Indexed p.tail) : Packet L M :=
  let v := reopen M p.tail h
  ⟨p.born,p.source,p.raw,p.listed ++ v.words,v.tail⟩

theorem expose_forget (M : ℕ) (p : Packet L N) (h : Indexed p.tail) :
    (exposePacket M p h).forget = p.forget := by
  simp only [exposePacket,Packet.forget,total_append,add_assoc,reopen_exact]

def raise (M : ℕ) (s : Archive L N) : Archive L M :=
  let v := reopen M s.state.tail s.indexed
  let ps := s.packets.attach.map fun p => exposePacket M p.val (s.originsIndexed _ p.property)
  ⟨⟨s.state.U,s.state.diagonal,s.state.regular ++ v.words,v.tail,s.state.pending⟩,ps,by
    change List.map _ (List.map _ _) = _
    simpa only [List.map_map,Function.comp_def,expose_forget,List.map_subtype,List.unattach_attach] using s.agree,
   reopen_indexed ..,by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact reopen_indexed ..,s.diag⟩

theorem raise_exact (M : ℕ) (s : Archive L N) (γ : ℝ) (ω : Disorder) (o : ℤ) :
    s.state.Exact γ ω o → (raise M s).state.Exact γ ω o := by
  simp only [State.Exact,State.regularValue,raise,total_append,add_assoc,reopen_exact,imp_self]

theorem raise_floor (M a : ℕ) (s : Archive L N) (ha : a ≤ N+1)
    (h : ∀ x ∈ s.state.regular, a ≤ x.degree) :
    ∀ x ∈ (raise M s).state.regular, a ≤ x.degree := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · have := reopen_floor M s.state.tail s.indexed x hx
    omega

def rotate (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ)
    (s : Archive 1 N) : Archive 1 N :=
  let G := shellList χ n ω o β a b s.state
  let O := principals s.state a b
  let ps := s.packets.map (oldPacket G) ++ O.map (newPacket N a G (newRaw χ n ω o s.state))
  ⟨weak χ n ω o β a b s.state,ps,by
    have h (x : Regular 1) : (newRaw χ n ω o s.state x).value =
        BoundedMBL.Interaction.ad (generator χ n ω o β a s.state x).value
          (bareDiagonal ω o 1 + total s.state.diagonal) + x.value := by
      rw [← frozen_reference ω o s.state.diagonal s.diag]
      exact rawRegular_value ..
    simp only [ps,List.map_append,List.map_map,Function.comp_def,forget_old,
      forget_new _ _ _ _ _ _ h,weak,← s.agree]
    simp [G,O,shellList,principals,List.map_map,Function.comp_def],
    ⟨s.indexed,indexed_words _ _ _⟩,by
      intro p hp
      rcases List.mem_append.mp hp with hm | hm
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
        exact ⟨indexed_deep _ _ _,s.originsIndexed q hq⟩
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
        exact indexed_deep _ _ _,by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact s.diag x h
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
        exact pinch_value q ▸ Matrix.isDiag_diagonal _⟩

end ImbrieModel.ScaleRun
