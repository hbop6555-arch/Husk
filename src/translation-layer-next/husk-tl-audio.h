/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * The host's audio output for a guest's mixer thread.
 *
 * Android audio engines (FMOD here) write interleaved 16-bit samples from a thread of their own and
 * expect each write to block until the audio has made room, which paces the mixer. This is that
 * sink, over AudioQueue (the same on macOS and iOS): a short ring the mixer fills and the audio
 * hardware drains.
 */
#ifndef HUSK_TL_AUDIO_H
#define HUSK_TL_AUDIO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Route the guest's audio output (tl_cocos_audio_hook) to the speakers. */
void tl_audio_install(void);

/* Silence the output and stop the clock while the game is not on screen (writers block until resumed). */
void tl_audio_set_paused(bool paused);

/* Streams of the mixer (husk-tl-dvm-audio.c) for native players (32-bit OpenSL ES): 16-bit interleaved PCM, 1 or 2
 * channels at any rate. open returns -1 when every stream is taken. write returns the frames taken: a blocking one waits
 * while the stream is full, a non-blocking one takes what fits; 0 once the stream is closed or the mixer was reset. */
int tl_audio_stream_open(int rate, int channels);
int tl_audio_stream_write(int id, const int16_t *pcm, int frames, bool blocking);
bool tl_audio_stream_alive(int id);   /* false once closed, or after a mixer reset */
int tl_audio_stream_pending(int id);  /* frames queued and not yet played, at tl_audio_mixer_rate() */
int tl_audio_mixer_rate(void);
void tl_audio_stream_play(int id, bool playing);
void tl_audio_stream_flush(int id);
void tl_audio_stream_volume(int id, float l, float r);
void tl_audio_stream_rate(int id, int rate);
void tl_audio_stream_close(int id);
/* A decoder over a whole file in memory (Ogg Vorbis, MP3, AAC, WAV, CAF, FLAC): takes data (freed when closed, or now if it
 * cannot be read); 16-bit output, at most 2 channels. */
void *tl_audio_decoder_open(uint8_t *data, size_t len, int *rate, int *channels, int64_t *frames);
int tl_audio_decoder_read(void *d, int16_t *pcm, int frames);
void tl_audio_decoder_seek(void *d, int64_t frame);
void tl_audio_decoder_close(void *d);

#ifdef __cplusplus
}
#endif

#endif
