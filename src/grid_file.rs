//! A grid file read by ranges: a remote file through the callbacks, or a file of the search path.
//!
//! PROJ reads a GeoTIFF grid block by block whichever it is (`GTiffGrid` over a `File`,
//! `src/grids.cpp`): only the blocks a point needs leave the file.

use std::fmt;
use std::io::{self, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::file_api::{ApiFile, FileAccess, FileApi};
use crate::network_chunks::RemoteFile;

/// The file of a grid whose chunks are read when a sample of them is needed.
#[derive(Debug)]
pub(crate) enum GridFile {
    Remote(RemoteFile),
    Local(LocalFile),
}

impl GridFile {
    /// Up to `len` bytes from `offset`, fewer at the end of the file.
    pub(crate) fn read_at(&mut self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        match self {
            Self::Remote(file) => file.read_at(offset, len).map_err(io::Error::other),
            Self::Local(file) => file.read_at(offset, len),
        }
    }

    /// The size of the file, once it is known.
    pub(crate) fn size(&self) -> Option<u64> {
        match self {
            Self::Remote(file) => file.size(),
            Self::Local(file) => Some(file.size),
        }
    }

    /// Whether the file changed while it was open. A file on disk is not watched, as in PROJ.
    pub(crate) fn has_changed(&self) -> bool {
        match self {
            Self::Remote(file) => file.has_changed(),
            Self::Local(_) => false,
        }
    }

    /// The whole file, when it is not larger than `max`.
    pub(crate) fn read_whole(&mut self, max: u64) -> Option<Vec<u8>> {
        match self {
            Self::Remote(file) => file.read_whole(max),
            Self::Local(file) => {
                let size = usize::try_from(file.size)
                    .ok()
                    .filter(|_| file.size <= max)?;
                file.read_at(0, size)
                    .ok()
                    .filter(|bytes| bytes.len() == size)
            }
        }
    }

    /// Closes the handle, if one is open. A later read opens the file again.
    pub(crate) fn release(&mut self) {
        match self {
            Self::Remote(file) => file.release(),
            Self::Local(file) => file.handle = None,
        }
    }

    /// [`Self::release`] for a file on disk, once a chunk is read: no descriptor stays open
    /// between two chunks. A remote file keeps its handle, which its next read follows on from.
    pub(crate) fn chunk_read(&mut self) {
        if let Self::Local(file) = self {
            file.handle = None;
        }
    }
}

/// A file of the search path, opened through the file API of its context when it has one.
pub(crate) struct LocalFile {
    path: PathBuf,
    api: Option<Arc<dyn FileApi>>,
    size: u64,
    handle: Option<Box<dyn ApiFile>>,
}

impl fmt::Debug for LocalFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalFile")
            .field("path", &self.path)
            .field("size", &self.size)
            .finish_non_exhaustive()
    }
}

impl LocalFile {
    /// Opens `path` in the current context, and leaves it open for the reads that follow.
    pub(crate) fn open(path: &Path) -> io::Result<Self> {
        let mut file = Self {
            path: path.to_path_buf(),
            api: crate::network::file_api(),
            size: 0,
            handle: None,
        };
        file.size = file.handle()?.seek(SeekFrom::End(0))?;
        Ok(file)
    }

    fn handle(&mut self) -> io::Result<&mut Box<dyn ApiFile>> {
        if self.handle.is_none() {
            let opened: Box<dyn ApiFile> = match &self.api {
                Some(api) => api.open(&self.path, FileAccess::ReadOnly)?,
                None => Box::new(std::fs::File::open(&self.path)?),
            };
            self.handle = Some(opened);
        }
        self.handle
            .as_mut()
            .ok_or_else(|| io::Error::other("the grid file is not open"))
    }

    fn read_at(&mut self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let len = u64::try_from(len).unwrap_or(u64::MAX);
        let file = self.handle()?;
        file.seek(SeekFrom::Start(offset))?;
        let mut bytes = Vec::new();
        file.take(len).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}
