import imbrie.QATestsEnds
import imbrie.QATestsStart

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

variable {P : PX.Params} {X : State L} {i : X.ord.idx} {b : ShellIx X.aIdx}
    {Y : GState L} {Q : PX.Params} {π : I1WPass.Prim Y.st}

theorem conn_positive (hX : GF.RosterSt P X) {a : X.aIdx}
    (ha : a ∈ Weak.conn X i) : 1 ≤ (X.atom a).grade := by
  obtain ⟨p,x,α,I,hk⟩ := (I1MSupp.conn_meets (hX.ordBk i) ha).1
  have hn := Finset.card_pos.mpr (hX.posBk a p x α I hk).1
  have hc := hX.posJ3 a p x α I hk
  rw [Atom.grade,hk]
  by_contra! h
  have he : p = 0 := by omega
  rw [he,mul_zero] at hc
  omega

theorem seed_shell {r a : ℕ}
    (hb : b ∈ Weak.shells X i)
    (hX : GF.RosterSt P X)
    (hdesc : ∀ z ∈ b.conns, Lifted X.part Y.st a (X.atom z).book)
    (hord : Lifted X.part Y.st (r+(a-1)) (X.ord.entry i).book)
    (hbase : Gen Q X.part Y π (X.ord.entry i).book r)
    (hone : ∀ z ∈ b.conns, Gen Q X.part Y π ((X.ord.entry i).book ∪ (X.atom z).book)
      (r + (X.atom z).grade)) :
    Start Q X.part Y π (Weak.tBook X i b) (r + shellCost X b + (a-1)) := by
  cases b with
  | base =>
    simp only [Weak.tBook,ShellIx.conns,List.map_nil,List.foldr_nil,Finset.union_empty,
      shellCost,List.sum_nil,add_zero]
    exact Or.inl hord
  | oneL _ z | oneR _ z | mixD _ _ z =>
    have hz : z ∈ Weak.conn X i := PX.conns_mem hb (by simp [ShellIx.conns])
    have hpos := conn_positive hX hz
    have hn := (I1MSupp.conn_meets (hX.ordBk i) hz).2
    rw [Finset.inter_comm] at hn
    refine Or.inr ⟨_,_,?_,hn,r,a,hbase,hdesc z (by simp [ShellIx.conns]),?_⟩
    · simp [Weak.tBook,ShellIx.conns]
    simp only [shellCost,ShellIx.conns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  | mixBC _ _ z w | mixBE _ _ z w =>
    have hz : z ∈ Weak.conn X i := PX.conns_mem hb (by simp [ShellIx.conns])
    have hpos := conn_positive hX hz
    have hn := (I1MSupp.conn_meets (hX.ordBk i) hz).2
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hzx,hix⟩ := Finset.mem_inter.mp hx
    refine Or.inr ⟨_,_,?_,?_,_,a,hone w (by simp [ShellIx.conns]),hdesc z (by simp [ShellIx.conns]),?_⟩
    · simp only [Weak.tBook,ShellIx.conns,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
        Finset.union_empty]
      ac_rfl
    · exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hix,hzx⟩⟩
    simp only [shellCost,ShellIx.conns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega

end QATests
