-- Written by formal/extract from src/network_builtin.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_http
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_builtin.BuiltinHttp where
  next : Int
  open' : (Array (Int × (String × (Array (String × String)))))
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.network_builtin.BuiltinHttp.table {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) : (Array (Int × (String × (Array (String × String))))) :=
  (.ok self.open' : Except Unit _).toOption.getD default

@[nospecialize] def Gen.network_builtin.BuiltinHttp.close_written {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) (handle : Gen.network.NetworkHandle) : (Array (Int × (String × (Array (String × String))))) := Id.run do
  let mut table := Gen.network_builtin.BuiltinHttp.table (α := α) self
  let t'1 := Rs.mapGet table handle.f0
  table := Rs.mapDel table handle.f0
  return table

@[nospecialize] def Gen.network_builtin.BuiltinHttp.close {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) (handle : Gen.network.NetworkHandle) : Unit := Id.run do
  let u_left := Gen.network_builtin.BuiltinHttp.close_written (α := α) self handle
  return ()

@[nospecialize] def Gen.network_builtin.MIN_RETRY_DELAY_MS {α : Type} [Num α] : α :=
  (500.0 : α)

@[nospecialize] def Gen.network_builtin.MAX_RETRY_DELAY_MS {α : Type} [Num α] : α :=
  (60000.0 : α)

@[nospecialize] def Gen.network_builtin.next_delay {α : Type} [Num α] (last : α) : (Option α) :=
  (let jitter := Gen.outside.nanoseconds (α := α); let delay := last * ((2.0 : α) + (((0.5 : α) * (Num.ofInt jitter : α)) / (1.0e9 : α))); if (decide (delay < (Gen.network_builtin.MAX_RETRY_DELAY_MS (α := α) : α))) then some delay else none)

@[nospecialize] def Gen.network_builtin.range_start {α : Type} [Num α] (reply : Gen.network_http.HttpReply) : (Option Int) := do
  let t'1 ← ((Gen.network_http.header_value (α := α)) reply.headers "content-range").or ((Gen.network_http.header_value (α := α)) reply.headers "Content-Range")
  let value := t'1
  let t'2 ← Rs.stripPrefix (Rs.trim value) (Rs.pStr "bytes")
  let range := t'2
  let t'3 ← Rs.splitOnce (Rs.trimStartMatches range (Rs.pAny #[' ', '='])) (Rs.pChar '-')
  let (first, _) := t'3
  (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim first)).toOption

@[nospecialize] def Gen.network_builtin.transient_reply {α : Type} [Num α] (reply : Gen.network_http.HttpReply) : Bool :=
  (decide ((reply.status = (429 : Int)) ∨ (reply.status = (500 : Int)) ∨ ((502 : Int) ≤ reply.status ∧ reply.status ≤ (504 : Int)))) || ((decide (reply.status = (400 : Int))) && (Rs.contains (Rs.fromUtf8Lossy reply.body) (Rs.pStr "RequestTimeout")))

@[nospecialize] def Gen.network_builtin.BuiltinHttp.get {α : Type} [Num α] (url : String) (offset : Int) (size_to_read : Int) : (Option ((Array Int) × (Array (String × String)))) := do
  let t'1 ← (if 0 ≤ size_to_read ∧ size_to_read ≤ (2 ^ 64 - 1) then Except.ok size_to_read else Except.error ()).toOption
  let last := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (offset + (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (t'1 - (1 : Int))))))
  let range := "bytes=" ++ (toString offset) ++ "-" ++ (toString last)
  let mut delay := (Gen.network_builtin.MIN_RETRY_DELAY_MS (α := α) : α)
  let mut found : (Option Gen.network_http.HttpReply) := none
  for _ in [0:Rs.loopFuel] do
    if ¬ (found.isNone = true) then break
    let (reply, transient) := (Gen.network_http.http_fetch (α := α)) url (some range)
    let t'2 := reply
    match t'2 with
    | some reply'3 =>
      if (reply'3.status < (300 : Int)) then
        found := some reply'3
      else
        match t'2 with
        | some reply'5 =>
          if ((reply'5.status = (416 : Int)) ∧ (offset > (0 : Int))) then
            return (← some (#[], reply'5.headers))
          else
            match t'2 with
            | some reply'7 =>
              if (((Gen.network_builtin.transient_reply (α := α)) reply'7) = true) then
                let t'9 ← (Gen.network_builtin.next_delay (α := α)) delay
                delay := t'9
              else
                match t'2 with
                | none =>
                  if (transient = true) then
                    let t'11 ← (Gen.network_builtin.next_delay (α := α)) delay
                    delay := t'11
                  else
                    match t'2 with
                    | _ =>
                      return (← none)
                | _ =>
                  match t'2 with
                  | _ =>
                    return (← none)
            | _ =>
              match t'2 with
              | none =>
                if (transient = true) then
                  let t'15 ← (Gen.network_builtin.next_delay (α := α)) delay
                  delay := t'15
                else
                  match t'2 with
                  | _ =>
                    return (← none)
              | _ =>
                match t'2 with
                | _ =>
                  return (← none)
        | _ =>
          match t'2 with
          | some reply'18 =>
            if (((Gen.network_builtin.transient_reply (α := α)) reply'18) = true) then
              let t'20 ← (Gen.network_builtin.next_delay (α := α)) delay
              delay := t'20
            else
              match t'2 with
              | none =>
                if (transient = true) then
                  let t'22 ← (Gen.network_builtin.next_delay (α := α)) delay
                  delay := t'22
                else
                  match t'2 with
                  | _ =>
                    return (← none)
              | _ =>
                match t'2 with
                | _ =>
                  return (← none)
          | _ =>
            match t'2 with
            | none =>
              if (transient = true) then
                let t'26 ← (Gen.network_builtin.next_delay (α := α)) delay
                delay := t'26
              else
                match t'2 with
                | _ =>
                  return (← none)
            | _ =>
              match t'2 with
              | _ =>
                return (← none)
    | _ =>
      match t'2 with
      | some reply'29 =>
        if ((reply'29.status = (416 : Int)) ∧ (offset > (0 : Int))) then
          return (← some (#[], reply'29.headers))
        else
          match t'2 with
          | some reply'31 =>
            if (((Gen.network_builtin.transient_reply (α := α)) reply'31) = true) then
              let t'33 ← (Gen.network_builtin.next_delay (α := α)) delay
              delay := t'33
            else
              match t'2 with
              | none =>
                if (transient = true) then
                  let t'35 ← (Gen.network_builtin.next_delay (α := α)) delay
                  delay := t'35
                else
                  match t'2 with
                  | _ =>
                    return (← none)
              | _ =>
                match t'2 with
                | _ =>
                  return (← none)
          | _ =>
            match t'2 with
            | none =>
              if (transient = true) then
                let t'39 ← (Gen.network_builtin.next_delay (α := α)) delay
                delay := t'39
              else
                match t'2 with
                | _ =>
                  return (← none)
            | _ =>
              match t'2 with
              | _ =>
                return (← none)
      | _ =>
        match t'2 with
        | some reply'42 =>
          if (((Gen.network_builtin.transient_reply (α := α)) reply'42) = true) then
            let t'44 ← (Gen.network_builtin.next_delay (α := α)) delay
            delay := t'44
          else
            match t'2 with
            | none =>
              if (transient = true) then
                let t'46 ← (Gen.network_builtin.next_delay (α := α)) delay
                delay := t'46
              else
                match t'2 with
                | _ =>
                  return (← none)
            | _ =>
              match t'2 with
              | _ =>
                return (← none)
        | _ =>
          match t'2 with
          | none =>
            if (transient = true) then
              let t'50 ← (Gen.network_builtin.next_delay (α := α)) delay
              delay := t'50
            else
              match t'2 with
              | _ =>
                return (← none)
          | _ =>
            match t'2 with
            | _ =>
              return (← none)
  let t'53 ← found
  let mut reply := t'53
  if (offset > (0 : Int)) ∧ (((Gen.network_builtin.range_start (α := α)) reply) ≠ (some offset)) then
    return (← none)
  reply := ({ reply with body := Rs.slice reply.body 0 size_to_read } : Gen.network_http.HttpReply)
  some (reply.body, reply.headers)

@[nospecialize] def Gen.network_builtin.BuiltinHttp.header {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) (handle : Gen.network.NetworkHandle) (name : String) : (Option String) := do
  let table := Gen.network_builtin.BuiltinHttp.table (α := α) self
  let t'1 ← Rs.mapGet table handle.f0
  let (_, headers) := t'1
  Option.map (fun (x__ : String) => x__) (((Gen.network_http.header_value (α := α)) headers (Rs.lower name)).or ((Gen.network_http.header_value (α := α)) headers name))

@[nospecialize] def Gen.network_builtin.BuiltinHttp.open'' {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) (url : String) (offset : Int) (size_to_read : Int) : (Except Gen.network.NetworkError Gen.network.OpenReply) := do
  let t'1 ← Rs.okOr ((Gen.network_builtin.BuiltinHttp.get (α := α)) url offset size_to_read) (Gen.network.NetworkError.Open ("cannot open " ++ url))
  let (data, headers) := t'1
  let id' := self.next
  let t'2 := Rs.mapGet (Gen.network_builtin.BuiltinHttp.table (α := α) self) id'
  return ({ handle := Gen.network.NetworkHandle.mk id', data := data } : Gen.network.OpenReply)

@[nospecialize] def Gen.network_builtin.BuiltinHttp.read_range {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) (handle : Gen.network.NetworkHandle) (offset : Int) (size_to_read : Int) : (Except Gen.network.NetworkError (Array Int)) := do
  let t'1 ← Rs.okOr (Option.map (fun ((url, _) : (String × (Array (String × String)))) => url) (Rs.mapGet (Gen.network_builtin.BuiltinHttp.table (α := α) self) handle.f0)) (Gen.network.NetworkError.ReadRange "unknown handle")
  let url := t'1
  let t'2 ← Rs.okOr ((Gen.network_builtin.BuiltinHttp.get (α := α)) url offset size_to_read) (Gen.network.NetworkError.ReadRange ("cannot read " ++ url))
  let (data, headers) := t'2
  let t'4 := handle.f0
  if Rs.mapHas (Gen.network_builtin.BuiltinHttp.table (α := α) self) t'4 then
    let t'7 := t'4
    pure ()
  return data

@[nospecialize] def Gen.network_builtin.BuiltinHttp.toNetworkCallbacks {α : Type} [Num α] (self : Gen.network_builtin.BuiltinHttp) : (Gen.network.NetworkCallbacks α) :=
  let base : (Gen.network.NetworkCallbacks α) := { (default : (Gen.network.NetworkCallbacks α)) with open' := Gen.network_builtin.BuiltinHttp.open'' (α := α) self, header := Gen.network_builtin.BuiltinHttp.header (α := α) self, read_range := Gen.network_builtin.BuiltinHttp.read_range (α := α) self, close := Gen.network_builtin.BuiltinHttp.close (α := α) self }
  base

@[nospecialize] def Gen.network_builtin.builtin_callbacks {α : Type} [Num α] : (Gen.network.Callbacks α) :=
  (Gen.network.Callbacks.new (α := α)) (Gen.network_builtin.BuiltinHttp.toNetworkCallbacks (α := α) (default : Gen.network_builtin.BuiltinHttp))

end ProjModel
