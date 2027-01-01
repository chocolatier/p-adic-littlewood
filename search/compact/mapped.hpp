// Optional read-only mappings for checkpoint payloads. These reduce
// private commit, but still need physical memory for fast random access.
#pragma once
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

template<class T> class MappedInput {
    std::vector<T> own;
    void* view=nullptr;
    std::size_t count=0;
    void release() noexcept {
        if (!view) return;
#ifdef _WIN32
        UnmapViewOfFile(view);
#else
        munmap(view,count*sizeof(T));
#endif
        view=nullptr;
        count=0;
    }
public:
    MappedInput()=default;
    MappedInput(std::vector<T>&& data):own(std::move(data)) {}
    MappedInput(const MappedInput&)=delete;
    MappedInput& operator=(const MappedInput&)=delete;
    MappedInput(MappedInput&& other) noexcept {
        *this=std::move(other);
    }
    MappedInput& operator=(MappedInput&& other) noexcept {
        if (this!=&other) {
            release();
            own=std::move(other.own);
            view=std::exchange(other.view,nullptr);
            count=std::exchange(other.count,0);
        }
        return *this;
    }
    ~MappedInput() {release();}
    std::size_t size() const {return view ? count : own.size();}
    std::size_t capacity() const {return view ? count : own.capacity();}
    const T* data() const {return view ? static_cast<const T*>(view) : own.data();}
    const T& operator[](std::size_t i) const {return data()[i];}
    MappedInput(const std::string& path,std::size_t n) {
        const std::size_t bytes=n*sizeof(T);
        if (bytes/sizeof(T)!=n) throw std::runtime_error("mapping length overflow");
        bool match=false;
#ifdef _WIN32
        HANDLE f=CreateFileA(path.c_str(),GENERIC_READ,FILE_SHARE_READ,nullptr,
                             OPEN_EXISTING,FILE_ATTRIBUTE_NORMAL,nullptr);
        if (f!=INVALID_HANDLE_VALUE) {
            LARGE_INTEGER len{};
            match=GetFileSizeEx(f,&len) && len.QuadPart>=0 &&
                  static_cast<std::uint64_t>(len.QuadPart)==bytes;
            if (match && n) {
                HANDLE section=CreateFileMappingW(f,nullptr,PAGE_READONLY,0,0,nullptr);
                if (section) {
                    view=MapViewOfFile(section,FILE_MAP_READ,0,0,bytes);
                    CloseHandle(section);
                }
            }
            CloseHandle(f);
        }
#else
        int fd=open(path.c_str(),O_RDONLY);
        if (fd>=0) {
            struct stat st{};
            match=fstat(fd,&st)==0 && st.st_size>=0 &&
                  static_cast<std::uint64_t>(st.st_size)==bytes;
            if (match && n) {
                view=mmap(nullptr,bytes,PROT_READ,MAP_PRIVATE,fd,0);
                if (view==MAP_FAILED) view=nullptr;
            }
            close(fd);
        }
#endif
        if (!match || (n && !view)) throw std::runtime_error("checkpoint mapping failed");
        count=n;
    }
};
