-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.public'.format_of {α : Type} [Num α] (kind : Gen.projections.gridshift.public'.Kind) (request : String) : String := Id.run do
  if request = "null" then
    return "null"
  let mut t'1 : (Array Int) := default
  match (Gen.projections.gridshift.read_grid (α := α)) request with
  | .ok (Gen.projections.gridshift.Source.Bytes bytes) =>
    t'1 := bytes
  | .ok (Gen.projections.gridshift.Source.Tiles _) =>
    return "gtiff"
  | .error _ =>
    return ""
  let bytes := t'1
  let t'2 := kind
  match t'2 with
  | Gen.projections.gridshift.public'.Kind.Horizontal =>
    if (((Gen.projections.gridshift.ntv2.is_ntv2 (α := α)) bytes) = true) then
      return "ntv2"
    else
      match t'2 with
      | Gen.projections.gridshift.public'.Kind.Horizontal =>
        if (((Gen.projections.gridshift.ntv1.is_ntv1 (α := α)) bytes) = true) then
          return "ntv1"
        else
          match t'2 with
          | Gen.projections.gridshift.public'.Kind.Horizontal =>
            if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
              return "gtiff"
            else
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Horizontal =>
                if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
                  return "ctable2"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Vertical =>
                        if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                          return "gtx"
                        else
                          match t'2 with
                          | Gen.projections.gridshift.public'.Kind.Generic =>
                            if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                              return "gtiff"
                            else
                              match t'2 with
                              | _ =>
                                return ""
                          | _ =>
                            match t'2 with
                            | _ =>
                              return ""
                      | _ =>
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Vertical =>
                      if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                        return "gtx"
                      else
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                    | _ =>
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Vertical =>
                      if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                        return "gtx"
                      else
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                    | _ =>
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
          | _ =>
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Horizontal =>
              if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
                return "ctable2"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Vertical =>
                      if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                        return "gtx"
                      else
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                    | _ =>
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
      | _ =>
        match t'2 with
        | Gen.projections.gridshift.public'.Kind.Horizontal =>
          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
            return "gtiff"
          else
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Horizontal =>
              if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
                return "ctable2"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Vertical =>
                      if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                        return "gtx"
                      else
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                    | _ =>
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
        | _ =>
          match t'2 with
          | Gen.projections.gridshift.public'.Kind.Horizontal =>
            if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
              return "ctable2"
            else
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
          | _ =>
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Vertical =>
              if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                return "gtiff"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                  return "gtx"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
  | _ =>
    match t'2 with
    | Gen.projections.gridshift.public'.Kind.Horizontal =>
      if (((Gen.projections.gridshift.ntv1.is_ntv1 (α := α)) bytes) = true) then
        return "ntv1"
      else
        match t'2 with
        | Gen.projections.gridshift.public'.Kind.Horizontal =>
          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
            return "gtiff"
          else
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Horizontal =>
              if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
                return "ctable2"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Vertical =>
                      if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                        return "gtx"
                      else
                        match t'2 with
                        | Gen.projections.gridshift.public'.Kind.Generic =>
                          if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                            return "gtiff"
                          else
                            match t'2 with
                            | _ =>
                              return ""
                        | _ =>
                          match t'2 with
                          | _ =>
                            return ""
                    | _ =>
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
        | _ =>
          match t'2 with
          | Gen.projections.gridshift.public'.Kind.Horizontal =>
            if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
              return "ctable2"
            else
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
          | _ =>
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Vertical =>
              if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                return "gtiff"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                  return "gtx"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
    | _ =>
      match t'2 with
      | Gen.projections.gridshift.public'.Kind.Horizontal =>
        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
          return "gtiff"
        else
          match t'2 with
          | Gen.projections.gridshift.public'.Kind.Horizontal =>
            if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
              return "ctable2"
            else
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Vertical =>
                    if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                      return "gtx"
                    else
                      match t'2 with
                      | Gen.projections.gridshift.public'.Kind.Generic =>
                        if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                          return "gtiff"
                        else
                          match t'2 with
                          | _ =>
                            return ""
                      | _ =>
                        match t'2 with
                        | _ =>
                          return ""
                  | _ =>
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
          | _ =>
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Vertical =>
              if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                return "gtiff"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                  return "gtx"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
      | _ =>
        match t'2 with
        | Gen.projections.gridshift.public'.Kind.Horizontal =>
          if (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true) then
            return "ctable2"
          else
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Vertical =>
              if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                return "gtiff"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Vertical =>
                  if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                    return "gtx"
                  else
                    match t'2 with
                    | Gen.projections.gridshift.public'.Kind.Generic =>
                      if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                        return "gtiff"
                      else
                        match t'2 with
                        | _ =>
                          return ""
                    | _ =>
                      match t'2 with
                      | _ =>
                        return ""
                | _ =>
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                  return "gtx"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
        | _ =>
          match t'2 with
          | Gen.projections.gridshift.public'.Kind.Vertical =>
            if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
              return "gtiff"
            else
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Vertical =>
                if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                  return "gtx"
                else
                  match t'2 with
                  | Gen.projections.gridshift.public'.Kind.Generic =>
                    if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                      return "gtiff"
                    else
                      match t'2 with
                      | _ =>
                        return ""
                  | _ =>
                    match t'2 with
                    | _ =>
                      return ""
              | _ =>
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
          | _ =>
            match t'2 with
            | Gen.projections.gridshift.public'.Kind.Vertical =>
              if (((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) request)) = true) then
                return "gtx"
              else
                match t'2 with
                | Gen.projections.gridshift.public'.Kind.Generic =>
                  if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                    return "gtiff"
                  else
                    match t'2 with
                    | _ =>
                      return ""
                | _ =>
                  match t'2 with
                  | _ =>
                    return ""
            | _ =>
              match t'2 with
              | Gen.projections.gridshift.public'.Kind.Generic =>
                if (((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true) then
                  return "gtiff"
                else
                  match t'2 with
                  | _ =>
                    return ""
              | _ =>
                match t'2 with
                | _ =>
                  return ""

@[nospecialize] def Gen.projections.gridshift.public'.Opened.open' {α : Type} [Num α] (kind : Gen.projections.gridshift.public'.Kind) (request : String) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.Opened α)) := do
  let t'1 ← Except.mapError (fun (fail : Gen.projections.gridshift.Fail) => match fail with | Gen.projections.gridshift.Fail.Missing => Gen.projections.gridshift.public'.GridError.NotFound request | Gen.projections.gridshift.Fail.Invalid => Gen.projections.gridshift.public'.GridError.Invalid request) (match kind with | Gen.projections.gridshift.public'.Kind.Horizontal => (Gen.projections.gridshift.open_horizontal (α := α)) request | Gen.projections.gridshift.public'.Kind.Vertical => (Gen.projections.gridshift.open_vertical (α := α)) request | Gen.projections.gridshift.public'.Kind.Generic => (Gen.projections.gridshift.open_generic (α := α)) request)
  let grids := t'1
  return ({ request := request, name := if request = "null" then "null" else ((Gen.projections.gridshift.opened_name (α := α)) request), format := (Gen.projections.gridshift.public'.format_of (α := α)) kind request, grids := grids } : (Gen.projections.gridshift.public'.Opened α))

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.open' {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.GenericShiftGridSet α)) := do
  let t'1 ← (Gen.projections.gridshift.public'.Opened.open' (α := α)) Gen.projections.gridshift.public'.Kind.Generic name
  return ({ opened := t'1 } : (Gen.projections.gridshift.public'.GenericShiftGridSet α))

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.open' {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) := do
  let t'1 ← (Gen.projections.gridshift.public'.Opened.open' (α := α)) Gen.projections.gridshift.public'.Kind.Horizontal name
  return ({ opened := t'1 } : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α))

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.open' {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) := do
  let t'1 ← (Gen.projections.gridshift.public'.Opened.open' (α := α)) Gen.projections.gridshift.public'.Kind.Vertical name
  return ({ opened := t'1 } : (Gen.projections.gridshift.public'.VerticalShiftGridSet α))

@[nospecialize] def Gen.projections.gridshift.public'.Opened.reopen {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Opened α)) (kind : Gen.projections.gridshift.public'.Kind) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.Opened α)) := do
  let mut self := self
  let t'1 ← (Gen.projections.gridshift.public'.Opened.open' (α := α)) kind self.request
  self := t'1
  return self

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.reopen {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.GenericShiftGridSet α)) := do
  let mut self := self
  let t'3 := Gen.projections.gridshift.public'.Opened.reopen (α := α) self.opened Gen.projections.gridshift.public'.Kind.Generic
  match t'3 with
  | .ok t'2 =>
    self := ({ self with opened := t'2 } : (Gen.projections.gridshift.public'.GenericShiftGridSet α))
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.reopen {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) := do
  let mut self := self
  let t'3 := Gen.projections.gridshift.public'.Opened.reopen (α := α) self.opened Gen.projections.gridshift.public'.Kind.Horizontal
  match t'3 with
  | .ok t'2 =>
    self := ({ self with opened := t'2 } : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α))
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.reopen {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : (Except Gen.projections.gridshift.public'.GridError (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) := do
  let mut self := self
  let t'3 := Gen.projections.gridshift.public'.Opened.reopen (α := α) self.opened Gen.projections.gridshift.public'.Kind.Vertical
  match t'3 with
  | .ok t'2 =>
    self := ({ self with opened := t'2 } : (Gen.projections.gridshift.public'.VerticalShiftGridSet α))
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

end ProjModel
